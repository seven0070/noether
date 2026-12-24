// Bridge to load Go's compiled noether.wasm (cmd/noether-wasm) inside V8 (workerd or Node.js).
// Zero external dependencies.

let cachedBridge = null;

/**
 * Initialize Noether's compiled WebAssembly verifier & translator.
 * @param {WebAssembly.Module | ArrayBuffer | Uint8Array} wasmSource
 * @param {object} [options]
 * @param {string} [options.wasmExecSource] Optional contents of Go's wasm_exec.js if globalThis.Go is not already defined.
 */
export async function initNoetherWasm(wasmSource, options = {}) {
  if (cachedBridge && globalThis.__noetherWasmReady) {
    return cachedBridge;
  }

  if (typeof globalThis.Go !== "function") {
    if (options.wasmExecSource) {
      // Evaluate Go's official runtime shim in global scope so globalThis.Go is registered.
      new Function(options.wasmExecSource)();
    } else {
      throw new Error(
        "globalThis.Go is missing; import wasm_exec.js before calling initNoetherWasm()"
      );
    }
  }

  const go = new globalThis.Go();
  let instance;
  if (wasmSource instanceof WebAssembly.Module) {
    instance = await WebAssembly.instantiate(wasmSource, go.importObject);
  } else {
    const res = await WebAssembly.instantiate(wasmSource, go.importObject);
    instance = res.instance;
  }

  // Go's wasm main() blocks on `select {}` so exported JS functions remain alive.
  go.run(instance).catch((err) => {
    console.error("noether-wasm runtime exited:", err);
  });

  if (!globalThis.__noetherWasmReady) {
    throw new Error("noether-wasm failed to register global exports");
  }

  cachedBridge = Object.freeze({
    verifyCert(certJSON) {
      const text = typeof certJSON === "string" ? certJSON : JSON.stringify(certJSON);
      return JSON.parse(globalThis.noetherVerifyCert(text));
    },
    verifyDRAT(cnfText, dratText) {
      return JSON.parse(globalThis.noetherVerifyDRAT(String(cnfText), String(dratText)));
    },
    translate(ncoreText, target = "english") {
      return JSON.parse(globalThis.noetherTranslate(String(ncoreText), String(target)));
    },
    auditLedger(jsonlText) {
      return JSON.parse(globalThis.noetherAuditLedger(String(jsonlText)));
    },
  });

  return cachedBridge;
}

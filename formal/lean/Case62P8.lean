import Book62

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit62_256 : test62 256 = true := by decide +kernel
private theorem hit62_257 : test62 257 = true := by decide +kernel
private theorem hit62_258 : test62 258 = true := by decide +kernel
private theorem hit62_259 : test62 259 = true := by decide +kernel
private theorem hit62_260 : test62 260 = true := by decide +kernel
private theorem hit62_261 : test62 261 = true := by decide +kernel
private theorem hit62_262 : test62 262 = true := by decide +kernel
private theorem hit62_263 : test62 263 = true := by decide +kernel
private theorem hit62_264 : test62 264 = true := by decide +kernel
private theorem hit62_265 : test62 265 = true := by decide +kernel
private theorem hit62_266 : test62 266 = true := by decide +kernel
private theorem hit62_267 : test62 267 = true := by decide +kernel
private theorem hit62_268 : test62 268 = true := by decide +kernel
private theorem hit62_269 : test62 269 = true := by decide +kernel
private theorem hit62_270 : test62 270 = true := by decide +kernel
private theorem hit62_271 : test62 271 = true := by decide +kernel
private theorem hit62_272 : test62 272 = true := by decide +kernel
private theorem hit62_273 : test62 273 = true := by decide +kernel
private theorem hit62_274 : test62 274 = true := by decide +kernel
private theorem hit62_275 : test62 275 = true := by decide +kernel
private theorem hit62_276 : test62 276 = true := by decide +kernel
private theorem hit62_277 : test62 277 = true := by decide +kernel
private theorem hit62_278 : test62 278 = true := by decide +kernel
private theorem hit62_279 : test62 279 = true := by decide +kernel
private theorem hit62_280 : test62 280 = true := by decide +kernel
private theorem hit62_281 : test62 281 = true := by decide +kernel
private theorem hit62_282 : test62 282 = true := by decide +kernel
private theorem hit62_283 : test62 283 = true := by decide +kernel
private theorem hit62_284 : test62 284 = true := by decide +kernel
private theorem hit62_285 : test62 285 = true := by decide +kernel
private theorem hit62_286 : test62 286 = true := by decide +kernel
private theorem hit62_287 : test62 287 = true := by decide +kernel
theorem batch62_8 : span test62 256 32 :=
  (add_spans test62 256 16 16
 (add_spans test62 256 8 8
 (add_spans test62 256 4 4
 (add_spans test62 256 2 2
 (add_spans test62 256 1 1
 (start_point test62 256 hit62_256)
 (start_point test62 257 hit62_257))
 (add_spans test62 258 1 1
 (start_point test62 258 hit62_258)
 (start_point test62 259 hit62_259)))
 (add_spans test62 260 2 2
 (add_spans test62 260 1 1
 (start_point test62 260 hit62_260)
 (start_point test62 261 hit62_261))
 (add_spans test62 262 1 1
 (start_point test62 262 hit62_262)
 (start_point test62 263 hit62_263))))
 (add_spans test62 264 4 4
 (add_spans test62 264 2 2
 (add_spans test62 264 1 1
 (start_point test62 264 hit62_264)
 (start_point test62 265 hit62_265))
 (add_spans test62 266 1 1
 (start_point test62 266 hit62_266)
 (start_point test62 267 hit62_267)))
 (add_spans test62 268 2 2
 (add_spans test62 268 1 1
 (start_point test62 268 hit62_268)
 (start_point test62 269 hit62_269))
 (add_spans test62 270 1 1
 (start_point test62 270 hit62_270)
 (start_point test62 271 hit62_271)))))
 (add_spans test62 272 8 8
 (add_spans test62 272 4 4
 (add_spans test62 272 2 2
 (add_spans test62 272 1 1
 (start_point test62 272 hit62_272)
 (start_point test62 273 hit62_273))
 (add_spans test62 274 1 1
 (start_point test62 274 hit62_274)
 (start_point test62 275 hit62_275)))
 (add_spans test62 276 2 2
 (add_spans test62 276 1 1
 (start_point test62 276 hit62_276)
 (start_point test62 277 hit62_277))
 (add_spans test62 278 1 1
 (start_point test62 278 hit62_278)
 (start_point test62 279 hit62_279))))
 (add_spans test62 280 4 4
 (add_spans test62 280 2 2
 (add_spans test62 280 1 1
 (start_point test62 280 hit62_280)
 (start_point test62 281 hit62_281))
 (add_spans test62 282 1 1
 (start_point test62 282 hit62_282)
 (start_point test62 283 hit62_283)))
 (add_spans test62 284 2 2
 (add_spans test62 284 1 1
 (start_point test62 284 hit62_284)
 (start_point test62 285 hit62_285))
 (add_spans test62 286 1 1
 (start_point test62 286 hit62_286)
 (start_point test62 287 hit62_287))))))
#print axioms batch62_8
end SparsePowers.Certificate.Sieve

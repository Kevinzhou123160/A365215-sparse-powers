import Book53

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit53_256 : test53 256 = true := by decide +kernel
private theorem hit53_257 : test53 257 = true := by decide +kernel
private theorem hit53_258 : test53 258 = true := by decide +kernel
private theorem hit53_259 : test53 259 = true := by decide +kernel
private theorem hit53_260 : test53 260 = true := by decide +kernel
private theorem hit53_261 : test53 261 = true := by decide +kernel
private theorem hit53_262 : test53 262 = true := by decide +kernel
private theorem hit53_263 : test53 263 = true := by decide +kernel
private theorem hit53_264 : test53 264 = true := by decide +kernel
private theorem hit53_265 : test53 265 = true := by decide +kernel
private theorem hit53_266 : test53 266 = true := by decide +kernel
private theorem hit53_267 : test53 267 = true := by decide +kernel
private theorem hit53_268 : test53 268 = true := by decide +kernel
private theorem hit53_269 : test53 269 = true := by decide +kernel
private theorem hit53_270 : test53 270 = true := by decide +kernel
private theorem hit53_271 : test53 271 = true := by decide +kernel
private theorem hit53_272 : test53 272 = true := by decide +kernel
private theorem hit53_273 : test53 273 = true := by decide +kernel
private theorem hit53_274 : test53 274 = true := by decide +kernel
private theorem hit53_275 : test53 275 = true := by decide +kernel
private theorem hit53_276 : test53 276 = true := by decide +kernel
private theorem hit53_277 : test53 277 = true := by decide +kernel
private theorem hit53_278 : test53 278 = true := by decide +kernel
private theorem hit53_279 : test53 279 = true := by decide +kernel
private theorem hit53_280 : test53 280 = true := by decide +kernel
private theorem hit53_281 : test53 281 = true := by decide +kernel
private theorem hit53_282 : test53 282 = true := by decide +kernel
private theorem hit53_283 : test53 283 = true := by decide +kernel
private theorem hit53_284 : test53 284 = true := by decide +kernel
private theorem hit53_285 : test53 285 = true := by decide +kernel
private theorem hit53_286 : test53 286 = true := by decide +kernel
private theorem hit53_287 : test53 287 = true := by decide +kernel
theorem batch53_8 : span test53 256 32 :=
  (add_spans test53 256 16 16
 (add_spans test53 256 8 8
 (add_spans test53 256 4 4
 (add_spans test53 256 2 2
 (add_spans test53 256 1 1
 (start_point test53 256 hit53_256)
 (start_point test53 257 hit53_257))
 (add_spans test53 258 1 1
 (start_point test53 258 hit53_258)
 (start_point test53 259 hit53_259)))
 (add_spans test53 260 2 2
 (add_spans test53 260 1 1
 (start_point test53 260 hit53_260)
 (start_point test53 261 hit53_261))
 (add_spans test53 262 1 1
 (start_point test53 262 hit53_262)
 (start_point test53 263 hit53_263))))
 (add_spans test53 264 4 4
 (add_spans test53 264 2 2
 (add_spans test53 264 1 1
 (start_point test53 264 hit53_264)
 (start_point test53 265 hit53_265))
 (add_spans test53 266 1 1
 (start_point test53 266 hit53_266)
 (start_point test53 267 hit53_267)))
 (add_spans test53 268 2 2
 (add_spans test53 268 1 1
 (start_point test53 268 hit53_268)
 (start_point test53 269 hit53_269))
 (add_spans test53 270 1 1
 (start_point test53 270 hit53_270)
 (start_point test53 271 hit53_271)))))
 (add_spans test53 272 8 8
 (add_spans test53 272 4 4
 (add_spans test53 272 2 2
 (add_spans test53 272 1 1
 (start_point test53 272 hit53_272)
 (start_point test53 273 hit53_273))
 (add_spans test53 274 1 1
 (start_point test53 274 hit53_274)
 (start_point test53 275 hit53_275)))
 (add_spans test53 276 2 2
 (add_spans test53 276 1 1
 (start_point test53 276 hit53_276)
 (start_point test53 277 hit53_277))
 (add_spans test53 278 1 1
 (start_point test53 278 hit53_278)
 (start_point test53 279 hit53_279))))
 (add_spans test53 280 4 4
 (add_spans test53 280 2 2
 (add_spans test53 280 1 1
 (start_point test53 280 hit53_280)
 (start_point test53 281 hit53_281))
 (add_spans test53 282 1 1
 (start_point test53 282 hit53_282)
 (start_point test53 283 hit53_283)))
 (add_spans test53 284 2 2
 (add_spans test53 284 1 1
 (start_point test53 284 hit53_284)
 (start_point test53 285 hit53_285))
 (add_spans test53 286 1 1
 (start_point test53 286 hit53_286)
 (start_point test53 287 hit53_287))))))
#print axioms batch53_8
end SparsePowers.Certificate.Sieve

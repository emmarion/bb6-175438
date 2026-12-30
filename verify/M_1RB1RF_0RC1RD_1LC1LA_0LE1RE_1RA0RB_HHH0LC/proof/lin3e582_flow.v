From L3 Require Import d0_to_e18_cycle e197_to_e356_size e206_to_e482_bill e206_to_e618_low e225_to_e226_exit e237_to_xx0_contact e27_to_e38_up
 e306_to_e534_residue e311_to_e525_entry e39_to_w48_pow e53_to_e231_rear e558_to_e583_call.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Export lin3e540_visit.
Import lin3e20_zone lin3e366_train lin3e539_limit lin3e41_tow lin3e34_tr lin3e525_tick lin3e526_scan lin3e299_loose lin3e521_scale lin3e558_quiet
 lin3e558_action lin3e257_budget lin3e258_forecast lin3e257_div lin3e537_drive lin3e233_mark lin3e281_clear lin3e280_gap lin3e529_join lin3e539_unwind
 lin3e673_carry lin3e526_child lin3e526_stop.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* All three kinds of visit return through the same prepared row. *)
Theorem transfer_route {fees P r s x t B a p b e w} :
 carries P r s x t B -> rowStep fees (Pnx P) x a p t b e w ->
 rowStep fees P r a p s b e (B w).
Proof.
 intro Frame. destruct Frame as [d r rs G g gf z P s C].
 intro A. destruct A as [db p z0 w V|f ds row ss p v t j h D S0 M|ds ss Q x v p D Y].
 - exact (ascendAt fees _ _ _ _ _ _ (parent_up (prepared d r rs G g gf _ C) V)).
 - refine (shortAt fees P r d (f::ds) s (row::ss) p eq_refl _ M).
   exact (conj C (conj D S0)).
 - exact (contactAt fees P r (d::ds) (s::ss) Q x v p (route_drive _ _ _ _ _ _ _ _ _ _ _ C D) Y).
Qed.

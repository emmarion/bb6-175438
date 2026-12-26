From L3 Require lin3e668_law lin3e697_pair lin3e698_second lin3e728_gain lin3e728_guard lin3e728_high lin3e728_low.
From Coq Require Import Arith Lia ZArith NArith.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e549_second.basePrice lin3e305_room.row_scale lin3e309_factors.base_power lin3e309_factors.root_power lin3e547_product.startMass lin3e83_law.pK lin3e39_inst.lam3 lin3e302_pure.factor.
From L3 Require Import lin3e697_pair.
Local Open Scope Z_scope.
Local Opaque lin3e653_start.horizonX lin3e549_normal.accepts lin3e554_source.initialUpper.
From L3 Require Import lin3e698_second lin3e668_law.
Local Open Scope Z_scope.
Local Opaque finalCall.
From L3 Require Import lin3e728_gain lin3e728_high lin3e728_low lin3e728_guard.
Local Open Scope nat_scope.
Local Transparent finalCall.
Lemma final_call_seven : finalCall 3391=844.
Proof. vm_compute. reflexivity. Qed.
Theorem fit_seven : endsFit 7 3391.
Proof.
 unfold endsFit. rewrite (proj1 second_seven),final_call_seven.
 split;[apply Nat.leb_le;vm_compute;reflexivity|]. split.
 - refine (price_high 7 840 418 125126 (le_n _) ltac:(lia) ltac:(lia) _ first_room_gain).
   rewrite scale_seven. vm_compute. discriminate.
 - refine (price_low 7 844 0 _ (le_n _) _ _ (Nat.le_0_l _) (low_zero 844)).
   + vm_compute. discriminate.
   + rewrite scale_seven. vm_compute. discriminate.
Qed.

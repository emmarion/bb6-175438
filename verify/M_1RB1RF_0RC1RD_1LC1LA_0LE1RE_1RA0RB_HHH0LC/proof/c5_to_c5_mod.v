(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e206_to_e482_bill e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e27_to_e38_up
 e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e53_to_e231_rear e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e348_mod.
Import lin3e27_law lin3e39_sz lin3e42_fast lin3e237_value lin3e257_div lin3e237_budget.
Lemma price_four P x g : price3 P x g=15*(price3 P x g / 15) /\ (price3 P x g/15) mod 4=3.
Proof.
 destruct (divisors P) as (b & c & E & _).
 assert (D:price3 P x g=15*(price3 P x g / 15)).
 { unfold price3. rewrite E. lia. }
 split;[exact D|].
 unfold price3 in *. unfold CD in *. fold (pc3 P) in *. rewrite !third_ff in *.
 rewrite Z.pow_2_r in D |- *. clear E. lia.
Qed.
Lemma bill_four P x g : RegA P -> (bill P x g/15) mod 4=0.
Proof.
 intros [R [_ D]].
 assert (E:phi3 P 0= -(28*Z.of_nat P+77)) by exact (psiO0_R P R D).
 assert (F:final3 P=4) by exact (uEcQ_R P R D).
 destruct (price_four P x g).
 unfold bill. lia.
Qed.
End lin3e348_mod.

Module lin3e348_residue.
Import lin3e9_unit lin3e9_inv lin3e214_end lin3e230_cost lin3e227_upper lin3e38_sz lin3e42_fast lin3e34_tr lin3e288_reserve lin3e297_threshold.
Lemma child_fee P gf :
 RegA P -> Z.of_nat P mod 4=0 -> thirdGap P gf mod 4=Z.of_N gf mod 4.
Proof.
 intros R H. unfold thirdGap. pose proof (ccUf_eq P R). unfold ccUf in *. lia.
Qed.
Lemma fees_mod P b :
 RegA P -> Z.of_nat P mod 4=0 ->
 (KR P+tollL P+8+MRof P b) mod 4=0.
Proof.
 intros R M. unfold tollL.
 rewrite <- (MRf_eq P R), <- (KRf_eq P R), <- (UKf_eq P R).
 unfold MRf,KRf,UKf,psiE0f,PEf. lia.
Qed.
Lemma save_value G a k t m :
 0<=k -> 0<=t -> 0<=m -> 0<=a ->
 k+t+8+m<=Z.of_N G ->
 Z.of_N (Z.to_N (Z.of_N (Z.to_N (Z.of_N G-4+4*a-k-t))-4-m))=
 Z.of_N G+4*a-(k+t+8+m).
Proof. intros. rewrite !Z2N.id by lia. lia. Qed.
Lemma save_mod P G a b :
 RegA P -> Z.of_nat P mod 4=0 -> rich P G ->
 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 thirdGap P (save P G a b) mod 4=Z.of_N G mod 4.
Proof.
 intros R M T A B Y.
 pose proof (cost_merge P b R Y) as H.
 pose proof (merge_floor P b R B) as U.
 destruct (costs_positive P (proj1 R)) as [K J].
 rewrite p4plus in U. unfold rich in T.
 pose proof (fees_mod P b R M) as F.
 assert (Z0:0<=MRof P b) by (clear - U;nia).
 assert (C:KR P+tollL P+8+MRof P b<=Z.of_N G) by (clear - T H;nia).
 assert (E:Z.of_N (save P G a b)=Z.of_N G+4*a-(KR P+tollL P+8+MRof P b)).
 { rewrite <- (save_value _ _ _ _ _ K J Z0 A C). unfold save,hold,gz,MRof. cbv zeta.
   f_equal. f_equal. ring. }
 rewrite child_fee by assumption. clear - F E. lia.
Qed.
End lin3e348_residue.

Module lin3e340_fee.
Import lin3b1_jump lin3e9_unit lin3e27_merge lin3e27_law lin3e237_value lin3e237_budget lin3e38_sz lin3e39_sz lin3e42_fast lin3e229_hit lin3e257_div.
Definition debt a p b c x := 32*a + 128*a*(x-b) - 23*p - 50 - b - 4*c.
Definition net a p l e b c x :=
 let f:=1024*(a*a) in let h:=debt a p b c x in
 22*f^2 - 120*(2*p+6)*(f+1) - 127 - 30*f*h +
 15*(x + (8*l+11*p+42) - 3 + (128*a*x+e-h)) +
 5*(2*f+12*(2*p+3)+55).
Lemma fee_form P b c x g :
 RegSz P -> Z.of_N g=hitCost P b c ->
 15*(token P x g-6)=net (4^Z.of_nat P) (Z.of_nat P) (Z.of_N (LpN P))
     (PEc (S P) (KR P) true) b c x.
Proof.
 intros R Eq. rewrite (proj1 (exact_fees P x g)).
 pose proof (hit_closed P b c x R) as H.
 unfold hitValue,hitY in H.
 assert (U:hitCost P b c-4=128*4^Z.of_nat P*x+PEc (S P) (KR P) true-
     debt (4^Z.of_nat P) (Z.of_nat P) b c x).
 { unfold debt. nia. }
 unfold yield3,price3. rewrite Eq,U.
 pose proof (OGPE_R _ R) as G. assert (O:OGc (S P) (KR P) true = 8*Z.of_N (LpN P)+11*Z.of_nat P+42+PEc (S P) (KR P) true) by lia. rewrite O.
 unfold CD. fold (pc3 P). rewrite third_ff.
 replace (Z.of_nat (pc3 P)) with (2*Z.of_nat P+3) by (unfold pc3;lia).
 unfold net. ring.
Qed.
Lemma fee_mod a p l e b c x t :
 p mod 4=0 -> e mod 4=0 -> b mod 4=3 -> x mod 4=3 ->
 15*(t-6)=net a p l e b c x -> (t-2) mod 4=3.
Proof. unfold net,debt. intros. lia. Qed.
Lemma charge_mod P : RegA P -> PEc (S P) (KR P) true mod 4=0.
Proof. intro R. rewrite <- (PEf_eq P R). unfold PEf. lia. Qed.
End lin3e340_fee.

Module lin3c5_mod.
(* The rule mod 4 at a contact with the rear: the reading of the contacted row has the class of its gap, so its parity decides whether the rear becomes a train; and the class of a gap born by a merge. *)
Local Open Scope nat_scope.
Section Merge.
Import lin3e41_tow.
Local Open Scope Z_scope.
Theorem merged_class d x u : lin3e42_fast.RegA (dP d) -> Z.of_nat (dP d) mod 4=0 ->
 lin3e261_birth.seedRoom d u -> lin3e537_cross.loneAdmission d x ->
 Z.of_N (lin3e619_balance.savedWord (dP d) x u) mod 4=u mod 4.
Proof.
 intros R P0 [U Seed] Lone. destruct (lin3e537_cross.lone_range d x Lone) as ([_ B] & _).
 pose proof (lin3e619_balance.mr_mono (dP d) x (dM d) B) as M.
 rewrite lin3e619_balance.exact_word by lia. clear Seed B M.
 pose proof (lin3e348_residue.fees_mod (dP d) x R P0) as F.
 pose proof (lin3e38_sz.KR_R _ (proj1 R)) as E. clear - F P0 E. lia.
Qed.
End Merge.

Section Contact.
Import lin3e42_fast lin3e348_mod lin3e213_train lin3e93_sweep lin3e41_tow lin3e292_price.
Local Open Scope Z_scope.
Theorem reading_class P x g G : (Z.of_nat (bres (reading P x g G)) = Z.of_N G mod 4)%Z.
Proof.
 pose proof (proj2 (price_four P x g)) as A. unfold bres. rewrite Z2Nat.id by lia. unfold reading. rewrite fourS. lia.
Qed.
End Contact.
End lin3c5_mod.

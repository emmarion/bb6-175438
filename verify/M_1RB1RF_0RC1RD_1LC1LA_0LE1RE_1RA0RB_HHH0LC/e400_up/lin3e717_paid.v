From L3 Require lin3e0_fastphi lin3e105_skel lin3e108_end lin3e111_marg lin3e123_tg lin3e20_zone lin3e223_place lin3e227_upper lin3e257_measured lin3e38_lvl lin3e38_sz lin3e504_hist lin3e573_order lin3e659_bound lin3e664_prefix lin3e669_origin lin3e671_law lin3e675_drop lin3e714_train lin3e715_saved lin3e717_cap lin3e717_gap lin3e93_sweep.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e38_sz lin3e111_marg lin3e123_tg lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e669_origin lin3e671_law lin3e714_train lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt p4 lin3e38_k2.kap2K.
From L3 Require Import lin3e0_fastphi lin3e108_end lin3e105_skel lin3e659_bound lin3e664_prefix lin3e675_drop lin3e715_saved lin3e717_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque wideMarker.
From L3 Require Import lin3e717_cap lin3e93_sweep.
Local Open Scope Z_scope.
Definition endBounds P y g :=
 BQ y<=Z.of_N g<=64*p4 P /\ rN g=3%nat.
Lemma toll_digit k : (7<=k)%nat -> tollL (upperP k) mod 4=0.
Proof.
 intro K. unfold tollL. rewrite (UK_R (upperP k) (regPL k 1 ltac:(lia))).
 unfold upperP,Pnx. lia.
Qed.
Lemma end_form P y g :
 BQ y<=g<=64*p4 P -> g mod 4=3 -> endBounds P y (Z.to_N g).
Proof.
 intros G D. pose proof (BQ_ge y). split;[lia|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4. lia.
Qed.
Theorem paid_end k u y :
 let d:=lowD k 3 in let r:=due k 0%nat in let h:=wideMarker d r u in
 let P:=upperP k in let x:=valueAt d r u h in
 (7<=k)%nat -> (rootDate k<=u)%nat -> (0<h)%nat -> (y<=limit P)%nat ->
 tollL P<=x -> endBounds P y (Z.to_N (x-tollL P)).
Proof.
 intros d r h P x K U J Y A.
 pose proof (proj1 (usable d r u (proj1 (bottom_ready k K)))) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (root_clearance k u h y K U ltac:(apply Nat.div_le_lower_bound;lia) Y) as D.
 fold d r x P in D. pose proof (BQ_ge y).
 apply end_form.
 - pose proof (price_ceiling k u K J) as V. fold d r h P x in V.
   pose proof (regPL k 1 ltac:(lia)) as L. change (RegSz P) in L.
   rewrite (AP_R _ L) in V. pose proof (L_A P L). unfold tollL.
   rewrite (UK_R P L),p4_eq. split;[unfold tollL in D,A;rewrite (UK_R P L) in D,A;lia|lia].
 - pose proof (marker_digit k u h K ltac:(lia)) as E. fold d r x in E.
   pose proof (toll_digit k K) as F. fold P in F. lia.
Qed.
Theorem lean_middle k u y K :
 let d:=lowD k 3 in let r:=due k 0%nat in let h:=wideMarker d r u in
 let P:=upperP k in let x:=valueAt d r u h in let D:=tollL P-x in
 (7<=k)%nat -> (rootDate k<=u)%nat -> (y<=limit P)%nat ->
 x<tollL P -> dropAt d x K -> BQ y<=Z.of_N (6*LpF K).
Proof.
 intros d r h P x D A U Y E (J & G & _).
 pose proof (proj1 (usable d r u (proj1 (bottom_ready k A)))) as B. fold h in B.
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (root_clearance k u h y A U ltac:(apply Nat.div_le_lower_bound;lia) Y) as L.
 fold d r x P in L. pose proof (BQ_ge y).
 rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6.
 change (0<=UKg K-(UKg P-x)) in G.
 rewrite (UKg_gen _ (proj1 J)),UKg_C in G. fold (tollL P) in G. lia.
Qed.

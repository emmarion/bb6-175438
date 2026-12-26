From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e503_price lin3e508_dist lin3s7_blk lin3r20_jumpc lin3e503_back lin3e508_bound lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma credit_ok y h :
 okW (lowW y h) <-> solvent y 0 0 h.
Proof.
 replace (lowW y h) with (above_base y 0 h++nil) by (symmetry;apply (base_split y 0 h)).
 change 0 with (Z.of_N 0).
 rewrite <-(enough_iff _ 0 0 h nil eq_refl),<-(ordinary y 0 h nil eq_refl).
 split.
 - intro A. destruct (ok_complete _ A) as (l & s & E). rewrite E. reflexivity.
 - destruct (okS _) as [[l s]|] eqn:E;[intro;exact (proj1 (okS_ok _ _ _ E))|discriminate].
Qed.
Lemma initial_ok y c : residue15 y 6 c -> (c=320 \/ c= -580) ->
 solvent y 0 0 5.
Proof.
 intros [z E] C. change (p4 6) with 4096 in E.
 apply credit_ok. rewrite lowW_mod.
 assert (V:(y mod 4096=2752 \/ y mod 4096=2692)%N).
 { pose proof (Z.mod_pos_bound (Z.of_N y) 4096 ltac:(lia)).
   destruct C as [->| ->];[left|right];apply N2Z.inj;rewrite N2Z.inj_mod;
   change (Z.of_N 4096) with 4096;rewrite Z.mod_eq in * by lia;
   first [change (Z.of_N 2752) with 2752;lia|change (Z.of_N 2692) with 2692;lia]. }
 change (4^N.of_nat 6)%N with 4096%N. destruct V as [->| ->];apply okb_ok;reflexivity.
Qed.
Lemma sign_dist y e x : residue15 y e x ->
 ~ (15|x) -> -p4 e<=x -> 2*x<=p4 e -> p4 e<=30*distance y e.
Proof.
 intros H B A C. destruct (dist_mod _ _ _ H) as [D [v V]].
 assert (P:0<15*distance y e+x).
 { destruct (Z_lt_ge_dec 0 (15*distance y e+x));[assumption|].
   exfalso. apply B.
   pose proof (quad_pos e). assert (R:0<=v) by nia. assert (0<=p4 e*v) by nia.
   exists (-distance y e). lia. }
 pose proof (quad_pos e). assert (1<=v) by nia. nia.
Qed.

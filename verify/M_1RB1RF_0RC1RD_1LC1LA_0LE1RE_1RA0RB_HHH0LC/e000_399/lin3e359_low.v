From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e82_word lin3e107_cfold lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e204_marker lin3e208_gaps lin3e197_turn lin3e197_bounds lin3e197_dash lin3e197_span lin3e204_end lin3e209_supply lin3e213_train lin3e359_size lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma low_exit p G : 10<=p -> permit p G ->
 (top_exit p G mod 4=3)%Z.
Proof.
 intros H M.
 destruct (W0_facts p ltac:(lia)) as (_ & L & _ & _ & _ & E).
 destruct (Ew4 (W0 p)) as (a & A).
 destruct (shrink_info _ _ M) as (B & _).
 apply (f_equal Z.of_N) in B. rewrite N2Z.inj_mod in B.
 change (Z.of_N 4) with 4%Z in B. change (Z.of_N 2) with 2%Z in B.
 pose proof (mass_formula (p-1)) as T. unfold trainMass in T.
 unfold top_exit,span.
 rewrite <- (lin3e93_sweep.dts_dtsN (p-1)),trainL_len,cl_P,L by (discriminate || reflexivity).
 cbn [hc kT tlen tc length].
 rewrite fourS in E. rewrite fourS. unfold afterE. lia.
Qed.
Lemma gap_residue ka i c x y :
 3<=ka -> S i<=i0K ka -> c<=4 ->
 drop_spec (P0K ka) (left_gap ka i c) x ->
 Z.of_nat y=top_exit (P0K ka) (left_gap ka i c) ->
 (Z.of_nat (beyondDb ka i x y) mod 4=1)%Z.
Proof.
 intros H J C D Y.
 pose proof (regular_supply _ _ _ _ _ H J C D Y) as F. cbv zeta in F.
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 pose proof (enabled ka i c H ltac:(lia) C) as M.
 pose proof (low_exit _ _ P M) as B.
 unfold beyondDb,gdead,endI,postI,payDb in F |- *.
 rewrite fourS in F |- *. lia.
Qed.

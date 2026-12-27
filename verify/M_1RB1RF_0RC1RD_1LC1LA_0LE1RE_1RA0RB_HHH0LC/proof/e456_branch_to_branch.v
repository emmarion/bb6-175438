(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e12_ret e111_to_e612_bound e116_to_e208_marker e19_to_e21_chk e26_to_e485_digits e36_to_e78_old e72_to_e74_stk
 e72_to_e76_stop e74_to_e196_spill e77_to_perf_ta e82_to_e456_cap e83_to_e89_tokj.
From L3 Require lin3e456_mar perf04_lp.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e456_fit.
Import lin3e196_num lin3e196_train lin3e123_tg lin3e123_chk lin3e111_marg lin3e456_mar lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition residue m b := bres (sweptI m b).
Lemma small_res m b : (residue m b<4)%nat.
Proof. destruct (bres_spec (sweptI m b)) as (_ & _ & H). exact H. Qed.
Theorem start_margin m b : Nat.odd m=true ->
 fitsT (sweptC m b) ((KV,1%nat,sweep_size m,residue m b),1000000000).
Proof.
 intro H. split.
 - split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
   left. exact (conj (small_res m b) eq_refl).
 - exists (4*scale m^3).
   pose proof (swept_margin m b H) as A. pose proof (sweep_volume m) as E.
   unfold sweptC. fold (sweep_size m). split.
   + cbn [Mg]. split;[lia|]. lia.
   + cbn [zl]. change UU with 4294967296. lia.
Qed.
End lin3e456_fit.

Module lin3e456_mod.
Import lin3e16_child lin3e35_kap lin3e72_ind lin3e35_hcr lin3e36_res lin3e36_resK lin3e21_res lin3e95_end lin3e98_real lin3e72_join lin3e96_ind
 lin3e137_end lin3e16_turn.
Local Open Scope Z_scope.
Lemma scale_res n :
 let F:=FF n in
 (exists a,F=4*a) /\ (exists b,F=4+6*b) /\ (exists c,F^2=16+120*c).
Proof.
 unfold FF. induction n as [|n IH]; cbv zeta in *.
 - split;[exists 4;reflexivity|]. split;[exists 2|exists 2];reflexivity.
 - destruct IH as ((a & A) & (b & B) & (c & C)).
   rewrite Nat.add_succ_l,Nat2Z.inj_succ,Z.pow_succ_r by lia.
   split;[eexists;reflexivity|]. split;[exists (2+4*b);lia|].
   exists (2+16*c). rewrite Z.pow_mul_l,C. ring.
Qed.
End lin3e456_mod.

Module lin3e456_branch.
Import lin3k_phi lin3e82_step lin3e35_kap lin3e36_res lin3e116_abs lin3e140_dth lin3e140_gap lin3e196_train lin3e456_fit lin3e456_mod lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma need_res m b : exists y,needL m b=4*y.
Proof.
 unfold needL. destruct (Ew_4 (ZL m b)) as [x X].
 rewrite X,p4_eq,Nat2Z.inj_succ,Z.pow_succ_r by lia.
 exists (x+(1-Z.of_nat (hL m))*4^Z.of_nat (qS m)+2*Z.of_nat (Lp (qS m-1))+2). ring.
Qed.
Local Open Scope nat_scope.
Local Opaque lin3e91_chain.Fb1R residue lin3e83_law.tokJ sweptC dead budget.
End lin3e456_branch.

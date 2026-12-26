(* lin3exi_levels (exploration): real levels in the lean band.  The test bandT and its soundness; the levels are in lin3exi_l704, lin3exi_l1124 (rounded arithmetic, width w4 = 1600 bits). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia Bool.
From L3 Require lin3ex7_pow lin3exg_test lin3exg_class lin3exf_root lin3exi_bottom lin3exi_o2 lin3e671_law lin3e83_law.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate.
Definition w4 : lin3ex7_pow.Width := {| lin3ex7_pow.wB:=Some 1600; lin3ex7_pow.wS:=1073741808; lin3ex7_pow.wS_ok:=eq_refl |}.
(* copied from lin3exg_148 *)
Lemma date_snd (wd:lin3ex7_pow.Width) k C : (7<=k)%nat -> 4<=C -> @lin3exg_test.dateX wd k C=true -> lin3exg_class.rwinx (Z.even C) (2^lin3e83_law.pK k) (lin3exf_root.XR k (C/2)).
Proof.
 intros K C4 H1. apply (lin3exg_test.date_strict k (C/2) (Z.even C) K (lin3exf_root.half2 k C K C4)).
 assert (M0:0<=lin3exg_test.mu) by (vm_compute;discriminate). assert (L0:0<=lin3exg_test.lam2) by (vm_compute;discriminate).
 unfold lin3exg_test.dateX in H1. unfold lin3exg_test.dateW. destruct (Z.even C);apply andb_prop in H1;destruct H1 as (A & B);
  first [apply (lin3exg_test.ge_snd k C K C4) in A;[|lia|lia]|apply (lin3exg_test.le_snd k C K C4) in A;[|lia|lia]];
  first [apply (lin3exg_test.ge_snd k C K C4) in B;[|lia|lia]|apply (lin3exg_test.le_snd k C K C4) in B;[|lia|lia]];split;assumption.
Qed.
Definition bandT (k:nat) (C:Z) : bool := (@lin3exg_test.dateX w4 k C && (@lin3exg_test.geX w4 k C (100*lin3exg_test.mu) 867 && @lin3exg_test.leX w4 k C (50*lin3exg_test.mu) 533))%bool.
Theorem band_level k C : (7<=k)%nat -> 4<=C -> Z.even C=false -> bandT k C=true ->
 Z.of_nat (lin3e671_law.rootDate k)=C /\ lin3exi_bottom.leanBand k /\ lin3exg_class.rootNoLaw k.
Proof.
 intros K C4 Ev H. apply andb_prop in H. destruct H as (Dt & H). pose proof (date_snd w4 k C K C4 Dt) as W. rewrite Ev in W.
 pose proof (lin3exf_root.half2 k C K C4) as H2. pose proof (lin3exg_class.a_range k (C/2) false K ltac:(lia) W) as (_ & R).
 assert (M0:0<lin3exg_test.mu) by reflexivity. apply andb_prop in H. destruct H as (A & B).
 apply (lin3exg_test.ge_snd k C K C4) in A;[|lia|lia]. apply (lin3exg_test.le_snd k C K C4) in B;[|lia|lia].
 apply (lin3exg_test.strict k (C/2) (100*lin3exg_test.mu) 867 K ltac:(lia) ltac:(lia) ltac:(lia) R) in A.
 assert (I:lin3exi_o2.inBand (2^lin3e83_law.pK k) (lin3exf_root.XR k (C/2))) by (split;[exact A|exact B]).
 split;[|split].
 - rewrite (lin3exg_class.c_form k (C/2) false K ltac:(lia) W). pose proof (Z.div_mod C 2 ltac:(lia)) as D. rewrite Zmod_odd,<-Z.negb_even,Ev in D. cbn [negb] in D. lia.
 - exact (lin3exi_o2.band_of k (C/2) K ltac:(lia) W I).
 - exists (C/2),false. split;[lia|split;[exact W|exact (lin3exi_o2.band_in_o2 k (C/2) K I)]].
Qed.

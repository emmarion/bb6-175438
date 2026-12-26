(* lin3xt2_levels (part law, MISSING ROOT at an EVEN date): the test missT k C (rounded arithmetic, width 1600 bits as lin3exi_levels) and its soundness:
   C is the root date, C is even, and AP < contact < toll, i.e. the premise of lin3xt2_root.root_leanE. date_snd copied from lin3exi_levels. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia Bool.
From L3 Require lin3ex7_pow lin3exg_test lin3exg_class lin3exf_root lin3xt2_root lin3x05_guard lin3e671_law lin3e83_law.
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
Definition missT (k:nat) (C:Z) : bool := (@lin3exg_test.dateX w4 k C && (@lin3exg_test.geX w4 k C 1 8 && @lin3exg_test.leX w4 k C 3 32))%bool.
Theorem miss_level k C : (7<=k)%nat -> 4<=C -> Z.even C=true -> missT k C=true ->
 Z.of_nat (lin3e671_law.rootDate k)=C /\ (lin3e671_law.rootDate k mod 2=0)%nat /\ lin3xt2_root.missE k.
Proof.
 intros K C4 Ev H. apply andb_prop in H. destruct H as (Dt & H). pose proof (date_snd w4 k C K C4 Dt) as W. rewrite Ev in W.
 pose proof (lin3exf_root.half2 k C K C4) as H2. pose proof (lin3exg_class.a_range k (C/2) true K ltac:(lia) W) as (_ & R).
 apply andb_prop in H. destruct H as (A & B).
 apply (lin3exg_test.ge_snd k C K C4) in A;[|lia|lia]. apply (lin3exg_test.le_snd k C K C4) in B;[|lia|lia].
 apply (lin3exg_test.strict k (C/2) 1 8 K ltac:(lia) ltac:(lia) ltac:(lia) R) in A.
 assert (Cf:Z.of_nat (lin3e671_law.rootDate k)=C).
 { rewrite (lin3exg_class.c_form k (C/2) true K ltac:(lia) W). pose proof (Z.div_mod C 2 ltac:(lia)) as D. rewrite Zmod_even,Ev in D. lia. }
 assert (NL:lin3exg_class.rootNoLaw k).
 { exists (C/2),true. split;[lia|split;[exact W|]]. unfold lin3exg_class.rgapx. split;lia. }
 assert (E2:(lin3e671_law.rootDate k mod 2=0)%nat).
 { pose proof (Nat.div_mod (lin3e671_law.rootDate k) 2 ltac:(lia)) as D. pose proof (Nat.mod_upper_bound (lin3e671_law.rootDate k) 2 ltac:(lia)).
   pose proof (Z.div_mod C 2 ltac:(lia)) as D2. rewrite Zmod_even,Ev in D2. lia. }
 split;[exact Cf|split;[exact E2|]].
 destruct (proj1 (lin3exg_class.nolaw_values k K) NL) as [(_ & X)|(O & _)];[exact X|lia].
Qed.

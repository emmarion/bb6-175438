From L3 Require perf04_lp.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e106_ea lin3e395_band lin3e406_wake lin3e106_kc lin3e197_guard lin3e108_end lin3e84_i4 lin3e91_chain.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma start_mod fb : initial_width 2 fb mod 4=3.
Proof.
 unfold initial_width. rewrite wake5,perf04_lp.lp3_eq. unfold WkGen. rewrite N_nat_Z.
 pose proof (kap2_P0 5 ltac:(lia)) as K. rewrite P0K_5 in K. rewrite K.
 vm_compute. reflexivity. Qed.
Lemma thr_mod : thrD 2 mod 4=2.
Proof.
 unfold thrD. rewrite roomNeed_eq,perf04_lp.lp4_eq,cF4_eq.
 vm_compute. reflexivity. Qed.
Lemma minimum n : (3<=S (S n)+2)%nat ->
 let p:=P0K (S (S n)+2) in
 (1<=p)%nat -> minGap n=2*Z.of_N (LpN p)+3*Z.of_nat p-1.
Proof.
 intros B p L. pose proof (UKg_gen p L) as E. unfold UKg in E.
 pose proof (kap3_P0K _ B) as K. fold p in K. rewrite kap_kapG,K,LpN_eq in E. unfold minGap. fold p. rewrite LpN_eq. lia.
Qed.
Lemma min_mod : minGap 2 mod 4=2.
Proof.
 rewrite minimum by (try lia;apply Nat2Z.inj_le;vm_compute;discriminate).
 vm_compute. reflexivity. Qed.

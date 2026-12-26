From L3 Require perf04_lp.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e196_num lin3e196_train lin3e123_tg lin3e123_chk lin3e111_marg lin3e456_mar lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition start6 (r:nat) : cst := (KV,1%nat,r,94207%N,1000000000).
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
Lemma sweep_size6 : sweep_size 3 = N.to_nat 94207.
Proof.
 unfold sweep_size,shortP,sizeC. rewrite perf04_lp.lp4_eq. vm_compute. reflexivity.
Qed.
Lemma initial6 b : fitsT (sweptC 3 b) (toT (start6 (residue 3 b))).
Proof.
 pose proof (start_margin 3 b eq_refl) as H. rewrite sweep_size6 in H. exact H.
Qed.

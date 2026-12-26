From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_wipe lin3d26_debris lin3d27_death lin3d31_child lin3d31_death lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e196_spill lin3e196_short lin3e196_born lin3e197_bounds lin3e197_dash lin3c9_glue lin3e197_span.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma stack_base m Fb irr gd R :
 DthAt m Fb irr gd R =
 lin3w_wipe.CHr (resN (Lres m Fb) (List.map (lin3e78_old.chk (S m + 2)) (seq (if irr then 1 else 0) (cntA m irr))))
   (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K (S m + 2)) 2)) (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^gd *> R).
Proof.
 unfold DthAt,cntA,Lres. destruct (Nat.even m);reflexivity.
Qed.
Theorem pair_base m b irr gd R :
  DthAt m b irr gd R -[tm]->+ pairAt m irr (Lres m b) gd R.
Proof.
  rewrite (stack_base m b irr gd R). set (L:=Lres m b).
  unfold pairAt. cbv zeta.
  assert (H : 2 <= cntA m irr).
  { pose proof (kL_ge m). unfold cntA. destruct (Nat.even m), irr; lia. }
  destruct (cntA m irr) as [|[|n]]; try lia. replace (S (S n) - 2) with n by lia.
  cbn [seq List.map].
  exact (proj1 (two_chunks (S m + 2) (if irr then 1 else 0)
    (resN L (List.map (lin3e78_old.chk (S m + 2)) (seq (S (S (if irr then 1 else 0))) n)))
    _ ltac:(lia) ltac:(unfold i0K; destruct irr; lia))).
Qed.
Theorem child_base m (irr:bool) :
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  exists X n h b K c, opening_data ka i X n h b K c /\
    forall Fb gd R, DthAt m Fb irr gd R -[tm]->+ opened m irr (Lres m Fb) gd R n h b K c.
Proof.
  intros ka i. assert (A : 3 <= ka) by (unfold ka; lia).
  assert (I : S i <= i0K ka) by (unfold i,i0K; destruct irr; lia).
  destruct (reaches_contact ka i A I) as (X & n & h & T & _ & W).
  destruct (spawn ka i X n h A I T) as (b & K & c & U & B & J & H & R1).
  exists X,n,h,b,K,c. split.
  - exact (conj T (conj U (conj B (conj J H)))).
  - intros Fb gd R. pose proof (pair_base m Fb irr gd R) as P.
    eapply progress_trans; [exact P|].
    eapply evstep_progress_trans; [apply W|apply R1].
Qed.
Theorem exit_base m (irr:bool) :
 let ka := S m + 2 in let i := if irr then 1 else 0 in
 exists X n h b K c x Z j, opening_result ka i X n h b K c x Z j /\
   forall Fb gd R, DthAt m Fb irr gd R -[tm]->+ leave m irr (Lres m Fb) gd R n h b K x Z j.
Proof.
  intros ka i. destruct (child_base m irr) as (X & n & h & b & K & c & D & T).
  assert (H : 3<=ka) by (unfold ka;lia).
  assert (I : i<=i0K ka) by (unfold i,i0K;destruct irr;lia).
  pose proof (enabled ka i c H I (proj1 (proj2 (proj2 D)))) as A.
  destruct (child_path _ _ A) as (Z & j & E & B).
  destruct (B 0inf 0inf) as (x & F & _).
  exists X,n,h,b,K,c. exists x,Z,j. split; [exact (conj D (conj F E))|].
  intros Fb gd R. pose proof (T Fb gd R) as S0r. set (L:=Lres m Fb) in *.
  set (l := resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2)))).
  destruct (B (ls l (c7toks (keyE h) b ++ K ++ [0;3+n])) ([S0]^^gd *> R)) as (y & J & R2).
  assert (x=y) by (unfold drop_spec in *;lia). subst y.
  eapply progress_trans; [exact S0r|exact R2].
Qed.

From BusyCoq Require BB62 Helper TM.
From L3 Require lin3s_frame.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d31_child lin3d31_death lin3e13_turn lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e137_cnt lin3e196_entry lin3e196_balance lin3b1_jump lin3r20_round lin3e35_cst lin3m2_ahalf.
Import ListNotations.
From L3 Require Import lin3e196_spill lin3e196_short lin3c2_coll lin3c2_phi lin3c9_glue lin3c3_marker lin3t_lang lin3e16_child.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma freeze_ok X : ~ In pBp X -> forall a K,
  exists b L, lin3s_frame.psweep (a::K) (enc (dg X ++ [0])) = Some (2::b::L).
Proof.
  induction X as [|x X IH]; intros H a K.
  - exists a,K. reflexivity.
  - assert (M : ~ In pBp X) by (intro J; apply H; right; exact J).
    destruct x; try (exfalso; apply H; left; reflexivity);
      cbn [dg pdig app enc dgt repeat lin3s_frame.psweep]; apply IH; exact M.
Qed.
Definition birth_cost p c :=
  dsweep (Vpl (S p)) tE = Some (enc (phiO p (2*Lp p-2)), tE,c).
Lemma born p : 1 <= p -> exists c, birth_cost p c /\ c <= 4.
Proof.
  intro P. destruct (child7_plain p tE P (or_introl eq_refl)) as [c D].
  exists c. split; [exact D|].
  unfold Vpl, WP in D. rewrite (WP_split p P) in D. cbn [dg pdig app] in D.
  change (1 :: 0 :: dg (blk p (Lp p - 2)) ++ [0]) with ([1;0] ++ dg (blk p (Lp p - 2)) ++ [0]) in D.
  rewrite (dsweep_dig [1;0] _ tE ltac:(discriminate) ltac:(repeat constructor) (or_introl eq_refl)) in D.
  destruct (rnd (blk p (Lp p - 2))) as [[v d] e]. destruct e; inversion D; lia.
Qed.
Lemma far_room ka i : 3 <= ka -> i <= i0K ka ->
 (3 * Z.of_nat (Lp (P0K ka)) + 4 <= farGap ka i)%Z.
Proof.
  intros H I. destruct (fresh_bounds ka i H I) as [A B].
  pose proof (proj1 (cOv_spec (PbK ka))) as F.
  pose proof (lin3e35_cst.cellsW_le (blk (PbK ka) 0)) as J. rewrite blk_len in J.
  unfold farGap, costE, lin3r20_round.gB.
  change 0%N with (N.of_nat 0) at 1. rewrite blkN_eq. pose proof (Pb_val ka H). lia.
Qed.
Definition newborn ka i l r n h b L c :=
  cfgR (ls l (c7toks (keyE h) b ++ L ++ [0; 3+n])) 2
    (enc (phiO (P0K ka) (2*Lp (P0K ka)-2)))
    ([S0]^^(Z.to_nat (farGap ka i) - c) *> trainD (P0K ka - 1) r).
Theorem spawn ka i X n h :
  3 <= ka -> S i <= i0K ka ->
  stopped (PbK ka) (atV ka i) (atB ka i) X n h ->
  exists b L c, birth_cost (P0K ka) c /\ c <= 4 /\
    lin3s_frame.psweep [3] (enc (dg X ++ [0])) = Some (2::b::L) /\
    Forall (le 2) (c7toks (keyE h) b ++ L) /\
    forall l r, contact ka i X n h l r -[tm]->+ newborn ka i l r n h b L c.
Proof.
  intros H I (_ & _ & N & _ & _ & B).
  assert (P : 1 <= P0K ka) by (unfold P0K; lia).
  destruct (born _ P) as (c & D & F).
  destruct (freeze_ok X N 3 []) as (b & L & M).
  exists b,L,c. split; [exact D|]. split; [exact F|]. split; [exact M|]. split.
  - pose proof (proj1 (psweep_eqv _ _ (le_n _) [3] (2::b::L) ltac:(repeat constructor) M)) as T.
    inversion T; subst. inversion H3; subst.
    destruct h as [|[|[|h]]]; cbn [keyE c7toks]; repeat (apply Forall_cons; [lia|]); assumption.
  - intros l r. pose proof (far_room ka i H ltac:(lia)) as A.
    unfold birth_cost in D. rewrite (Vpl_head _ P) in D.
    pose proof (lin3c2_coll7 (keyE h) l n _ _ _ _ _ _ _ _
       ([S0]^^(Z.to_nat (farGap ka i)-c) *> trainD (P0K ka - 1) r) M D) as Y.
    rewrite frozen_ls', keyE_T, keyE_g in Y by lia.
    unfold contact, rest. rewrite WOv_D7. unfold PbK. rewrite (Vpl_head _ P).
    replace (Z.to_nat (farGap ka i)) with (c + (Z.to_nat (farGap ka i)-c)) by lia.
    rewrite zeros_split. exact Y.
Qed.
Definition opening_data ka i X n h b L c :=
  stopped (PbK ka) (atV ka i) (atB ka i) X n h /\
  birth_cost (P0K ka) c /\ c <= 4 /\
  lin3s_frame.psweep [3] (enc (dg X ++ [0])) = Some (2::b::L) /\
  Forall (le 2) (c7toks (keyE h) b ++ L).
Definition opened m (irr:bool) L gd R n h b K c :=
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  newborn ka i (resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr - 2))))
    (DdE *> [S0]^^gd *> R) n h b K c.
Theorem uniform_child m (irr:bool) :
  let ka := S m + 2 in let i := if irr then 1 else 0 in
  exists X n h b K c, opening_data ka i X n h b K c /\
    forall Fb gd R, exists L, DthAt m Fb irr gd R -[tm]->+ opened m irr L gd R n h b K c.
Proof.
  intros ka i. assert (A : 3 <= ka) by (unfold ka; lia).
  assert (I : S i <= i0K ka) by (unfold i,i0K; destruct irr; lia).
  destruct (reaches_contact ka i A I) as (X & n & h & T & _ & W).
  destruct (spawn ka i X n h A I T) as (b & K & c & U & B & J & H & R1).
  exists X,n,h,b,K,c. split.
  - exact (conj T (conj U (conj B (conj J H)))).
  - intros Fb gd R. destruct (pair_death m Fb irr gd R) as [L P].
    exists L. eapply progress_trans; [exact P|].
    eapply evstep_progress_trans; [apply W|apply R1].
Qed.

(* When the child is gone its parent takes up its stack and dies in the gap that is left. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require register_end frozen_contact margin_range margin_small.
From L3 Require Import frozen_word row_visit.

Import machine_rules sweep_tape sweep_round register_round register_jump digit_pass frozen_word frozen_first_round register_state register_cells
 register_end frozen_contact_table frozen_contact reading_table reading_step raw_register margin_range margin_small.
Local Open Scope nat_scope.
(* What a register leaves is a word on the tape. *)
Lemma tail_word st e : exists n,isWord (fun r=>endTail st ([S0]^^e *> r)) n.
Proof.
 enough (T:exists n,isWord (endTail st) n).
 { destruct T as (n & T). exists (n+e). exact (word_app _ _ _ _ T (word_gap e)). }
 destruct st as [[[k Hd] q] V]. unfold endTail. destruct (length Hd) as [|h];[|eexists;exact (word_train (endBy k) (S (S (q-2))) 0)].
 destruct (left_word k (q-2)) as (Y & U & _ & E). eexists. exists ([S1]^^7++flat (T1::Y)++tc U). split;[intro r;rewrite E,rs_flat,!Str_app_assoc;reflexivity|reflexivity].
Qed.
(* A frozen word wakes as the register s. If s reads the object behind it and ends in the gap g, this is the life of the word. *)
Lemma own_life p Y s V H obj len st GG g : 2<=p -> Tp::T1::Y=(regP [0%nat] (word_block.wFresh (p-1))) ->
 (forall l r,cfgS s V l 2 ([S0]^^(N.to_nat H) *> r)=cfgR l 2 (regP [0%nat] (blk (p-1) (Lp (p-1) - 4))) (tc t1 *> [S0]^^(N.to_nat H) *> r)) ->
 Rep s V H -> reading_step.StepOKL s obj len st -> endOK st -> (endNeed st<=Z.of_nat g)%Z ->
 (Z.of_nat GG=Z.of_nat (2+clS s V+N.to_nat H+len)+endGap st)%Z ->
 OneLife Y (fun r=>tc t1 *> [S0]^^(hcost p) *> [S0]^^(N.to_nat H) *> obj ([S0]^^g *> r))
  (fun r=>endTail st ([S0]^^(Z.to_nat (Z.of_nat g-endNeed st)) *> r)) GG.
Proof.
 intros Hp EY Small HR HS HE Hg EZ l r. change (regP [0%nat] (word_block.wFresh (p-1))) with (Tp::T1::enc (0::dg (word_block.wFresh (p-1))++[0])%nat) in EY. injection EY as ->.
 eapply evstep_trans;[exact (sweep_sound [1] _ t1 _ _ _ (base l 2) _ (woken_round p Hp))|].
 destruct (reading_step.step_run _ _ _ _ _ _ HS HR l 2 ([S0]^^g *> r)) as (X & D & j & A & Go & C).
 destruct (gap_end st X D g HE A Hg l j r) as (y & Run & E). replace y with GG in Run by lia.
 rewrite Small in Go. exact (evstep_trans _ _ _ _ Go (progress_evstep _ _ _ Run)).
Qed.
(* A contact with a frozen word whose wake is the whole life of the child:
   the woken register runs to blank tape and leaves GG blanks. The parent
   then reads one digit pair more and dies. *)
Theorem parent_dies q I x G p s obj len st V H n l (GG g:nat) : let s0:=(K1,[0],q,I):sst in
 2<=p -> Rep s0 x G -> bres I=0 -> 5<=q -> (BQ q<=I<=4*p4 q-BQ q)%Z ->
 (forall l r,cfgS s V l 2 ([S0]^^(N.to_nat H) *> r)=cfgR l 2 (regP [0%nat] (blk (p-1) (Lp (p-1) - 4))) (tc t1 *> [S0]^^(N.to_nat H) *> r)) ->
 Rep s V H -> reading_step.StepOKL s obj len st -> endOK st ->
 (Z.of_nat GG=Z.of_nat (2+clS s V+N.to_nat H+len)+endGap st)%Z ->
 (Z.of_nat GG=4*I+10+p4 (S (S q))+8*Z.of_nat (Lp q)+Z.of_nat g)%Z ->
 exists X, cfgS s0 x l n ([S0]^^(N.to_nat G) *> fzB p (tc t1 *> [S0]^^(hcost p) *> [S0]^^(N.to_nat H) *> obj 0inf)) -[tm]->+
  row_visit.ready l ([S0]^^(X-2) *> train Short (S q) g (endTail st 0inf)) /\
  (Z.of_nat X=Z.of_nat (n+clS s0 x+N.to_nat G)+4*I+p4 (S (S q))-4*Z.of_nat q+8)%Z.
Proof.
 intros s0 Hp HR B0 Hq Low Small HV HS HE EZ EG. pose proof (BQ_ge q) as Bq. pose proof (four_pos (S (S q))) as Pos. pose proof (register_climb.Lp_ge q) as Lq.
 destruct (frozen_v_start.fzr_split p Hp) as (Y & EY & EF).
 set (g0:=Z.to_nat (endNeed st)).
 pose proof (own_life p Y s V H obj len st GG g0 Hp EY Small HV HS HE ltac:(unfold g0;lia) EZ) as Life.
 set (child:=fun r:side=>tc t1 *> [S0]^^(hcost p) *> [S0]^^(N.to_nat H) *> obj ([S0]^^g0 *> r)) in Life.
 destruct (tail_word st (Z.to_nat (Z.of_nat g0-endNeed st))) as (B & Wb). set (be:=fun r=>endTail st _) in Life,Wb.
 pose proof (word_app _ _ _ _ (ex_intro _ (tc t1) (conj (fun r=>eq_refl) eq_refl)) (word_app _ _ _ _ (word_gap (hcost p)) (word_app _ _ _ _ (word_gap (N.to_nat H)) (word_app _ _ _ _ (proj1 HS) (word_gap g0)))):isWord child _) as Wc.
 pose proof (word_app _ _ _ _ (word_fz p) Wc:isWord (fun r=>fzB p (child r)) _) as Wf. rewrite fzcl_eq,EF in Wf.
 pose proof (life_cells _ _ _ _ _ _ Life Wc Wb) as C0.
 assert (Mq:Mg s0 (BQ q)) by (split;[clear;lia|unfold zl;lia]).
 assert (Pre:prepared FromEven (GG+3) s0 (next (contact FromEven) s0 (Z.of_nat (GG+3)))) by
  (exists [0],q,I,(BQ q);repeat (split;[first [reflexivity|exact Mq|left;exact B0|lia]|]);lia).
 destruct (first_run _ _ _ _ _ _ x G (impact_first FromEven (GG+3) s0 _ (fun r=>fzB p (child r)) be _ B
   Pre Wf ltac:(cbn [rl rtl];lia)
   ltac:(exists Y,child;cbn [opened];rewrite Nat.add_sub;split;[intro r;unfold fzB,frozen_v.fzV;rewrite EF;reflexivity|exact Life])) Wb HR l n 0inf)
  as (x1 & G1 & n1 & R1 & Run & C1).
 unfold s0 in R1,Run,C1. cbn [next contact turn kind more plus] in R1,Run,C1. change (1+q) with (S q) in R1,Run,C1. set (V1:=(p4 1*I+5-Z.of_nat (GG+3))%Z) in *.
 assert (EV:(V1=4*I+2-Z.of_nat GG)%Z) by (unfold V1;change (p4 1) with 4%Z;lia).
 pose proof (rep_floor _ _ _ _ _ _ R1) as Fl. cbn [length] in Fl.
 assert (Eg:(-endNeed (KE,[0%nat],S q,V1)=Z.of_nat g)%Z) by (cbn [endNeed];replace (S q-1) with q by lia;lia).
 destruct (own_end KE [0] (S q) V1 x1 G1 ltac:(lia) R1 ltac:(lia) ltac:(lia) l n1 (be 0inf)) as (y & RD & EX). rewrite Eg,Nat2Z.id,end_train in RD by lia.
 exists (y+2). rewrite Nat.add_sub. split;[|unfold s0 in *;cbn [endGap length tofs rl rtl] in *;lia].
 pose proof (evstep_progress_trans _ _ _ _ Run RD) as Go. unfold child,be in Go. rewrite !tape_walk.zeros_inf in Go. exact Go.
Qed.

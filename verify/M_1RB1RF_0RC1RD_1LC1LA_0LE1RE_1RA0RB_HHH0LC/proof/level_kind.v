(* The kinds of a level by the number of gaps left at its end, and the register that starts there. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require frozen_train gap_level_ratio level_death level_number list_read machine_rules margin_range pair_first pinch_register price_register
 reading_step register_jump register_round register_state row_gaps size_costs size_level token_formula token_window trail_broad trail_end trail_turn
 train_left word_bounds word_value pair_turn pair_last_scale.
From L3 Require Import row_visit counter_level counter_levels frozen_word level_wake margin_law size_regular wake_level_end.
Import ListNotations.
Import register_late trail_turn level_wake counter_levels wake_level_count counter_level_numbers pinch_register Individual62 machine_rules
 level_death frozen_train register_state word_value contact_child_words register_jump level_gaps size_level token_formula token_window pair_turn
 margin_range size_regular margin_law register_round row_gaps price_register list_read size_costs train_left level_number pair_first trail_end
 reading_step trail_broad raw_register.
Local Open Scope Z_scope.
Local Opaque lp.
(* The register that wakes at the end of a level stays below the common bound. *)
Lemma wake_cap m : wakeCost m<=startCap m.
Proof.
 destruct (seq_ratio m) as (_ & (_ & Hg) & _ & _ & (_ & Hh) & _). destruct (size_unit m) as (Q & D). cbv zeta in Hg,Hh. rewrite <-register_size.fourS,D in Hg,Hh.
 pose proof (ClE_cap (S m) ltac:(lia)) as C. destruct (landing_law (S m) ltac:(lia) 0) as (F & F1 & _). pose proof (lev_am (S m)). rewrite D in F.
 set (f:=child_behind_parent.FF _) in *. pose proof (Z.mul_le_mono_nonneg_r 1 f f ltac:(lia) ltac:(lia)). pose proof (register_size.pow4_lin (PK (S m+2))) as L.
 unfold wakeCost,startCap. rewrite Q. lia.
Qed.
Local Transparent lp.
Local Open Scope nat_scope.
(* The step of the metered routes (pinch, fold, line) is the step of the child: the run and the length law.  The names below are other names of those in reading_step. *)
Notation StepM := reading_step.StepOKL.
Notation StepM_trans := reading_step.StepOKL_trans.
Definition metAt (M:Z) (n:nat) (P:sst->Prop) (obj:side) (c:Q*tape) : Prop :=
 exists s W G t, P s /\ Rep s W G /\ c=counted n s W G t obj /\ meter M s W G t.
Theorem met_step M n (P Q:sst->Prop) (obj obj2:side) src mid : src -[tm]->+ mid -> metAt M n P obj mid ->
 (forall s,P s -> reading_step.reads_to s obj obj2 Q) -> exists dst,src -[tm]->+ dst /\ metAt M n Q obj2 dst.
Proof.
 intros Run (s & W & G & t & A & Rp & -> & Mt) H. destruct (H s A) as (o & len & e & St & E & Qe).
 pose proof (reading_step.StepOKL_law _ _ _ _ _ _ St Rp) as L. destruct (reading_step.step_run _ _ _ _ _ _ St Rp (Lpin n) t obj2) as (W' & G' & t' & Rp' & X & Eq).
 unfold counted in Run. rewrite E in Run. eexists. split;[exact (progress_evstep_trans _ _ _ _ Run X)|].
 exists e,W',G',t'. exact (conj Qe (conj Rp' (conj eq_refl (meter_move _ _ _ _ _ _ _ _ _ _ Mt L Eq)))).
Qed.
(* The bound with which the pinch, the fold and the line start. *)
Notation metS n := (metAt (pinch_register.startCap n) n).
Local Open Scope Z_scope.
(* The value with which the child starts is in the upper quarter of its range. *)
Lemma child_value m : Nat.even m=false -> let X:=p4 (PK (S m+2)) in let I:=Ew (WcE m)-Z.of_nat (GE m) in 48*X<=I /\ 64*I<=4095*X.
Proof.
 intros E X I. destruct (seq_ratio m) as (Q0 & _ & _ & (I0 & _) & _ & Rg). rewrite (proj1 (even_S m E)) in Rg.
 destruct (size_unit m) as (Q & D). fold X in D. rewrite register_size.fourS in D. cbv zeta in Q0,I0,Rg. rewrite D in Q0,I0,Rg.
 pose proof (word_value.Lp_ge5 (qE m-1) ltac:(lia)) as L5. destruct (register_head.ew_blk (qE m-1) (Lp (qE m-1)-4) ltac:(lia)) as (_ & V).
 pose proof (word_bounds.cellsW_le (WcE m)) as C. rewrite blk_len in C. pose proof (Lp_Z (qE m-1)) as L. replace (S (qE m-1)) with (qE m) in L by lia.
 pose proof (gap_level_ratio.hcost_le4 (qE m)) as H. unfold I. lia.
Qed.
Local Open Scope nat_scope.
(* A fold starts with the reserve that its route uses. *)
Lemma init_margin m :
 let k:=S m+2 in Nat.even m=true ->
 exists b, margin margin_rate.entry (p4 (PK k)) K1 0 (PK k+4) b (sEA m).
Proof.
 intros k E. destruct (seq_ratio m) as (_ & _ & _ & _ & _ & Rg). destruct (size_unit m) as (Q & D). fold k in Q,D. cbv zeta in Rg.
 rewrite Nat.even_succ,<-Nat.negb_even,E in Rg. cbn [negb] in Rg. rewrite <-register_size.fourS,D in Rg. set (X:=p4 (PK k)) in *.
 pose proof (p4plus 4 (PK k)) as U. fold X in U. change (p4 4) with 256%Z in U. replace (4+PK k) with (PK k+4) in U by lia.
 exists (bres (4*IE m+28-hE m)). unfold sEA. rewrite Q. replace (S (PK k+3)) with (PK k+4) by lia.
 apply (margin_rate.born _ _ K1 [] _ _ (4*IE m+28-hE m-2*(256*X))%Z);[split;discriminate| |];unfold Mg,zl,margin_rate.entry;rewrite U;[lia|].
 change (margin_rate.keep K1 X) with (32*X)%Z. lia.
Qed.
Local Open Scope Z_scope.
Definition remaining_side ka i t Gx R := trailR (GsT ka i t Gx) R.
(* THE LAST PAIR OF A PINCH makes one full turn: a register comes, and its amount pays the whole toll. So the row in front of the pair becomes the last
   token, a train stands behind it, and the pinch goes on by its own law. *)
Theorem zero_to_start m t Gx R c :
 let ka:=(S m+2)%nat in let a:=(listEnd ka-1)%nat in
 Nat.odd m=true -> tokJ ka a 2<=14 ->
 TrS ka a t Gx R (residual ka a 2 (Lres m)) c ->
 exists g h b dst,3*Z.of_nat g=14-tokJ ka a 2 /\ ranged (PK ka) (N.of_nat h) /\ register_residue.rN (N.of_nat h)=1%nat /\ c -[tm]->+ dst /\
  metS m (margin margin_rate.entry (p4 (PK ka)) K1 1 (PK ka+3) b) (train Short (P0K ka+2) h (train Long (S (PK ka)) g (remaining_side ka (a-2) t Gx R))) dst.
Proof.
 intros ka a O T Start. assert (K:(3<=ka)%nat) by (unfold ka;lia). pose proof (list_read.list_long ka K) as Many.
 pose proof (proj2 (list_read.fits_iff ka (S a) K) ltac:(unfold a;lia)) as Fa. pose proof (proj2 (proj2 (proj2 Start))) as Back.
 set (rest:=remaining_side ka (a-2) t Gx R). change (trailR _ _) with rest in Back.
 pose proof (tok_div3 ka a 2) as D. pose proof (K14 ka K) as L. change (KR (PK ka)+6-3*price_register.tollL (PK ka)=14) in L.
 replace a with ((a-2)+2)%nat in Fa by (unfold a;lia). destruct (trail_start ka K (a-2) (Lres m) rest Fa) as (c1 & Go & C). replace ((a-2)+2)%nat with a in Go,C by (unfold a;lia).
 set (g:=Z.to_nat (remT ka a 2-price_register.tollL (PK ka))).
 assert (Turn:c1 -[tm]->+ ready (Lres m) ([S0]^^(N.to_nat (Z.to_N (tok1 ka a)-2)) *> train Long (S (PK ka)) g rest)).
 { pose proof (row_visit.toll_walk (PK ka) (remT ka a 2) _ _ _ _ ltac:(unfold PK;lia) ltac:(lia) C) as Turn. rewrite Z_N_nat in Turn.
   rewrite train_S. unfold openTrain. replace (6*Lp (PK ka))%nat with (N.to_nat (6*LpN (PK ka))) by (rewrite LpN_eq;lia).
   exact (progress_evstep_trans _ _ _ _ Turn (walk_ready (gs:=[(6*LpN (PK ka))%N]) _ _ (brings_two C) eq_refl)). }
 destruct (pinch_law m (train Long (S (PK ka)) g rest) O) as (h & b & s & W & n & G & Dh & Rh & Ms & HR & EC & Run).
 exists g,h,b. eexists. split;[unfold g;lia|]. split;[exact Dh|]. split;[exact Rh|]. split;[|exists s,W,G,n;exact (conj Ms (conj HR (conj eq_refl (meter_start _ _ _ _ _ HR EC))))].
 replace (Z.to_nat (lastTok m-2)) with (N.to_nat (Z.to_N (tok1 ka a)-2)) in Run by (unfold lastTok;fold ka a;lia).
 exact (evstep_progress_trans _ _ _ _ Back (progress_trans _ _ _ _ Go (progress_trans _ _ _ _ Turn Run))).
Qed.
Local Open Scope nat_scope.
(* The residue r of the level gives the parity of the next level and the number of gaps, one or two, left at the end of the level's own list. On a line (o) the list is one gap shorter. *)
Lemma left_count o n r : level n mod 4=r -> Nat.even (S n)=Nat.odd r /\ leftCountO o (S n)=if xorb o ((r =? 1) || (r =? 2)) then 2 else 1.
Proof.
 assert (R:level n mod 4=(S n mod 4+3) mod 4) by (rewrite Nat.Div0.add_mod_idemp_l;f_equal;unfold level;lia).
 assert (C:Nat.even (cntA (S n) o)=xorb o (2 <=? S n mod 4)).
 { pose proof (cnt_par (S n)) as C. destruct o;[|exact C]. rewrite irr_less,Nat.even_succ in C. rewrite <-Nat.negb_odd,C. reflexivity. }
 pose proof (Nat.mod_upper_bound (S n) 4 ltac:(lia)) as B. intros <-. unfold leftCountO. rewrite C,R.
 rewrite (Nat.div_mod_eq (S n) 4) at 1. rewrite Nat.even_add,Nat.even_mul. clear - B.
 destruct (S n mod 4) as [|[|[|[|k]]]];[..|lia];split;reflexivity.
Qed.
Local Open Scope Z_scope.
Theorem child_entry m :
 let k:=(S m+2)%nat in let i:=(listEnd k-2)%nat in
 Nat.even m=false ->
 exists d,Train (scE m) [mark k i 3;L6K k] d /\
  margin margin_rate.entry (p4 (PK k)) K1 1 (PK k+4) 2 d.
Proof.
 intros k i E.
 pose proof (last_mark m 1 ltac:(lia)) as L. cbv zeta in L. rewrite E in L. change (expOK i 3 /\ tokJ k i 4<capK k<=tokJ k i 3) in L. destruct L as (X & _ & T).
 assert (A:(3<=k)%nat) by (unfold k;lia).
 destruct (mark_price k i 3 A X ltac:(pose proof (capK_big k A);lia)) as (_ & G). rewrite capK_L in T.
 pose proof (child_value m E) as Ib. cbv zeta in Ib. set (I:=Ew (WcE m)-Z.of_nat (GE m)) in *. clearbody I. fold k in Ib.
 destruct (size_unit m) as (Q & _). fold k in Q. replace (qE m-1)%nat with (PK k+2)%nat by lia.
 pose proof (compare_p4 10 (PK k) ltac:(pose proof (proj1 (large_scale k A));unfold PK;lia)) as XL. change (p4 10) with 1048576 in XL. set (X0:=p4 (PK k)) in *. pose proof (p4plus 2 (PK k)) as Eq2. change (p4 2) with 16 in Eq2. fold X0 in Eq2. replace (2+PK k)%nat with (PK k+2)%nat in Eq2 by lia.
 assert (H1:8*X0+25<=Z.of_N (mark k i 3)<=64*X0).
 { pose proof (L_A (PK k)) as D. fold X0 in D. unfold mark in *. fold X0 in G. lia. }
 assert (H2:Z.of_N (L6K k)=8*X0-2).
 { rewrite N2Z.inj_mul. pose proof (L_A (PK k)) as D. fold X0 in D.
   change (Z.of_N 6) with 6. lia. }
 destruct (margin_law.mark_K1 (PK k+2) I (mark k i 3) ltac:(rewrite Eq2;lia) ltac:(lia)) as (c1 & C1 & D1 & V1).
 destruct (margin_law.mark_K1 (S (PK k+2)) (4*I+c1-Z.of_N (mark k i 3)) (L6K k) ltac:(rewrite register_size.fourS,Eq2;lia) ltac:(lia)) as (c2 & C2 & D2 & V2).
 eexists. split;[exact (train_cons _ _ _ _ _ V1 (train_one _ _ _ V2))|].
 replace (PK k+4)%nat with (S (S (PK k+2))) by lia. match goal with |- margin _ _ _ _ _ _ (_,_,_,?V)=>set (J:=V);assert (R2:bres J=2%nat) by (unfold bres,J;lia) end.
 pose proof (margin_rate.born margin_rate.entry X0 K1 [0%nat] (S (S (PK k+2))) J (40*X0)) as Go. rewrite R2 in Go.
 apply Go;[split;discriminate| |];unfold J,Mg,zl,margin_rate.entry;rewrite !register_size.fourS,Eq2;[lia|].
 change (margin_rate.keep K1 X0) with (32*X0). lia.
Qed.
Local Open Scope nat_scope.
(* The meter bounds the cells of the tape by the size of the register. *)
Lemma meter_span e M k Hd q I W G t :
 q+16<=e -> (M<=p4 (e-7))%Z -> (-4*p4 q<=I)%Z -> Rep (k,Hd,q,I) W G -> meter M (k,Hd,q,I) W G t ->
 (Z.of_nat (frozen_train.span (k,Hd,q,I) W G t)<=p4 (e-5))%Z.
Proof.
 intros L U J A X.
 pose proof (reading_step.phi_le k Hd q I (proj1 (reading_step.rep_up _ _ _ _ _ _ A))) as Ph.
 unfold meter in X. cbn [reading_step.ivS] in X.
 pose proof (compare_p4 (q+9) (e-7) ltac:(lia)) as Y. rewrite register_size.p4plus in Y. change (p4 9) with 262144%Z in Y.
 replace (e-5) with (S (S (e-7))) by lia. rewrite !fourS. pose proof (register_size.four_pos q). lia.
Qed.

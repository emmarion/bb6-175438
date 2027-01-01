(* A register with a head digit dies in a wide gap; without one it freezes there. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require landing_residue reading_step word_even_child.
From L3 Require Import frozen_word row_visit size_regular.

Import price_register register_state machine_rules sweep_tape sweep_round register_round register_jump word_block register_head word_value
 frozen_word register_cells word_even_child reading_table reading_step tape_walk raw_register.
Local Open Scope nat_scope.
Lemma cfgK_P k Hd W l n r : k <> KV -> cfgK k Hd W l n r = cfgR l n (regP Hd W) (tc (kT k) *> r).
Proof. intro Hk. destruct k; [reflexivity|reflexivity|congruence]. Qed.
Lemma fresh_cells p : 1 <= p -> (Z.of_N (cellsW (wFresh p)) <= 3 * Z.of_nat p)%Z.
Proof. intro Hp. destruct (fresh_word p Hp) as (_ & _ & HL & _). pose proof (word_bounds.cellsW_le (wFresh p)) as H. rewrite HL in H. lia. Qed.
Import row_visit.
(* After closing, every carrier has the same two counters and prefix.
   Only the train behind the prefix depends on the carrier. *)
Definition endBy k := match k with KE => Short | K1 => Long | KV => Wide end.
Definition power q := (p4 (q+3))%Z.
Definition freeze_tape k q r :=
  if isV k then fzV q r else fzB (q-1) (tc (kT k) *> r).
(* What a register of kind k and size p+2 leaves at its end. With h head digits it dies and leaves a train, with none it
   stops and leaves a frozen word. A register that wakes that word finds the train of the same kind in it. *)
Definition leftBy k h p r :=
  match h with 0 => freeze_tape k (S (S p)) r | _ => train_left.train (endBy k) (S (S p)) 0 r end.
(* The word that a stopped register of kind j leaves is a register at its first index. *)
Lemma left_word j p : let w:=blk (S p) (Lp (S p)-2) in exists Y U, (rin (isV j) [0] w,tin (isV j) (kT j) w)=(Tp::T1::Y,U) /\
 forall r, leftBy j 0 p r=[S1]^^7 *> rs (T1::Y) (tc U *> r).
Proof.
 intro w. destruct j.
 - exists (fzr (S p)),tE. split;[exact (f_equal2 pair (eq_sym (fzr_eq (S p))) eq_refl)|reflexivity].
 - exists (fzr (S p)),t1. split;[exact (f_equal2 pair (eq_sym (fzr_eq (S p))) eq_refl)|reflexivity].
 - destruct (open_word None w (blk_ne (S p) _ ltac:(lia))) as (Y & U & E & R). specialize (R []).
   unfold w in R. rewrite <- (child_collision.child_collision_stack.WP_split (S p) ltac:(lia)) in R. exists (enc Y),U. split;[exact (f_equal (fun R => (enc (fst R), snd R)) E)|].
   intro r. change (leftBy KV 0 p) with (word_even_child.fzV (S (S p))). unfold word_even_child.fzV.
   rewrite (f_equal (fun R => enc (fst R)) R : word_even_child.fzVw (S (S p))=T1::enc Y),(f_equal snd R : vtail (blk (S (S p)) (Lp (S (S p))-1))=U). reflexivity.
Qed.
(* The head count of a register KE with h head digits when it has crossed a train or a word and has the kind k. *)
Definition exitHead h k := match k with K1=>1-h | _=>h end.
(* THE END OF A REGISTER in its gap. Without a head digit it freezes, with one it dies, and both ends are one tape: the head stands where the register
   stood, then come y blanks and what the register leaves (leftBy). Of the blanks behind its gap it takes endNeed, and y is everything spent so far plus
   endGap. Both depend on the register alone. *)
Definition endOK (st:sst) : Prop := let '(k,Hd,q,V) := st in 2<=q /\ (8*Z.of_nat q+4<=V+Z.of_nat (length Hd)*p4 (S q))%Z.
Definition endGap (st:sst) : Z := let '(k,Hd,q,V):=st in (V+Z.of_nat (length Hd)*p4 (S q)-4*Z.of_nat q+tofs k-2)%Z.
Definition endNeed (st:sst) : Z :=
 match st with
 | (_,[],q,V) => V+word_cell_count.Tthr q+2
 | (_,_,q,V) => V+p4 (S q)+8*Z.of_nat (Lp (q-1))+8
 end%Z.
Definition endTail (st:sst) r := let '(k,Hd,q,_):=st in leftBy k (length Hd) (q-2) r.
Lemma end_train k h q V g r : 2<=q -> endTail (k,[h],q,V) ([S0]^^g *> r)=train (endBy k) q g r.
Proof. intro Q. unfold endTail. cbn [length leftBy]. rewrite <-train_zeros. replace (S (S (q-2))) with q by lia. reflexivity. Qed.
(* The gap holds everything that the register needs. Overflow changes the first digit of the last word from two to three and adds one cell. *)
Theorem own_end k Hd q V W G : let st:=(k,Hd,q,V) in 2<=q -> Rep st W G -> (8*Z.of_nat q+4<=Z.of_N G)%Z -> (endNeed st<=0)%Z ->
 forall l n r, exists y, cfgS st W l n ([S0]^^(N.to_nat G) *> r) -[tm]->+ ready l ([S0]^^y *> endTail st ([S0]^^(Z.to_nat (-endNeed st)) *> r)) /\
 Z.of_nat y=(Z.of_nat (n+clS st W+N.to_nat G)+endGap st)%Z.
Proof.
 intros st Q R L Need l n r. pose proof (proj1 R) as H. destruct Hd as [|h [|h2 hs]];[| |discriminate H].
 - destruct (life_ends k q V W G (Z.to_nat (-endNeed st)) R ltac:(lia) ltac:(unfold st,endNeed in *;lia)) as (y & Y & Run).
   exists (n+y). split;[|unfold st,endGap;cbn [length];lia]. eapply progress_trans;[exact (Run l n r)|]. rewrite <-ready_zeros. unfold st,endTail,overW. cbn [length leftBy]. replace (S (S (q-2))) with q by lia.
   unfold freeze_tape. destruct (isV k).
   + exact (tape_walk.ovf_pp_wipe l [] _ _ _).
   + rewrite <- (frozen_block.wov_fzB (q-1) _ ltac:(lia)). unfold register_cost.WOv. rewrite Str_app_assoc, <- rs_flat. replace (S (q-1)) with q by lia. exact (tape_walk.ovf_pp_wipe l [] _ _ _).
 - pose proof (back_cost q Q) as E. pose proof (toll_fresh (q-1) : landing_residue.UKg (q-1)=_) as B. pose proof (toll_nonneg (q-1) : (0<=landing_residue.UKg (q-1))%Z) as T0.
   assert (F:(-(V+bk q)=landing_residue.UKg (q-1)-endNeed st)%Z) by (unfold st,endNeed;lia).
   destruct (backoff k h q V W G Q R L ltac:(lia) l n r) as (X & X6 & Run & P & _). exists (X-2).
   split;[|unfold st,endGap in P|-*;cbn [length];lia]. unfold st at 2. rewrite end_train by exact Q. rewrite F in Run.
   pose proof (dies (isV k) (kT k) (q-1) (kT_ok k) ltac:(lia) (ls l [2;X]) (Z.to_nat (landing_residue.UKg (q-1)-endNeed st)) (Z.to_nat (-endNeed st)) r
    ltac:(change (tollL (q-1)) with (landing_residue.UKg (q-1));lia)) as End.
   replace (endW _ _) with (endBy k) in End by (destruct k;reflexivity).
   rewrite <-(open_train (endBy k) q) by lia.
   exact (evstep_progress_trans _ _ _ _ Run (progress_evstep_trans _ _ _ _ End (register_view.walk_return X l _ ltac:(lia)))).
Qed.
(* Blanks behind a register may be counted into its gap: they lower its value. *)
Lemma join_gap k Hd q V W G a : Rep (k,Hd,q,V) W G -> Rep (k,Hd,q,(V-Z.of_nat a)%Z) W (G+N.of_nat a).
Proof. unfold Rep. replace (V-Z.of_nat a+Z.of_N (G+N.of_nat a))%Z with (V+Z.of_N G)%Z by lia. auto. Qed.
(* A register that ends before the next word: g blanks behind its gap are counted into it. *)
Theorem gap_end st W G g : endOK st -> Rep st W G -> (endNeed st<=Z.of_nat g)%Z -> forall l n r, exists y,
 cfgS st W l n ([S0]^^(N.to_nat G) *> [S0]^^g *> r) -[tm]->+ ready l ([S0]^^y *> endTail st ([S0]^^(Z.to_nat (Z.of_nat g-endNeed st)) *> r)) /\
 Z.of_nat y=(Z.of_nat (n+clS st W+N.to_nat G)+endGap st)%Z.
Proof.
 destruct st as [[[k Hd] q] V]. intros (Q & Low) R Need l n r. pose proof (proj1 R) as H. pose proof (visit_landing.Tthr_range q). apply (join_gap _ _ _ _ _ _ g) in R.
 assert (E:(endNeed (k,Hd,q,V-Z.of_nat g)=endNeed (k,Hd,q,V)-Z.of_nat g)%Z) by (destruct Hd;cbn [endNeed];lia).
 destruct (own_end k Hd q _ W _ Q R ltac:(destruct Hd as [|h [|]];[| |discriminate H];cbn [endNeed length] in *;lia) ltac:(lia) l n r) as (y & Run & Y).
 rewrite <-zeros_add. replace (N.to_nat G+g) with (N.to_nat (G+N.of_nat g)) by lia. rewrite E,Z.opp_sub_distr,Z.add_comm in Run.
 exists y. split;[exact Run|]. unfold clS,endGap in *. cbn [kindS] in *. lia.
Qed.
(* A continuation of blanks has every gap that is needed. *)
Corollary blank_end s obj len st : reading_step.StepOKL s obj len st -> endOK st ->
 forall W G, Rep s W G -> forall l n, exists y,
 cfgS s W l n ([S0]^^(N.to_nat G) *> obj 0inf) -[tm]->+ ready l ([S0]^^y *> endTail st 0inf) /\
 Z.of_nat y=(Z.of_nat (n+clS s W+N.to_nat G+len)+endGap st)%Z.
Proof.
 intros H E W G R l n. destruct (reading_step.step_run _ _ _ _ _ _ H R l n 0inf) as (X & D & j & A & Run & C).
 destruct (gap_end st X D (Z.to_nat (endNeed st)) E A ltac:(lia) l j 0inf) as (y & T & Eq). rewrite zeros_inf in Run. rewrite !zeros_inf in T.
 exists y. split;[exact (evstep_progress_trans _ _ _ _ Run T)|lia].
Qed.
(* The marker read by a register whose value is known. *)
Lemma exact_mark h q I a : (0<=I+p4 (S q))%Z ->
 reading_step.StepOKL (KE,[h],q,I) (fun r=>mk6 *> [S0]^^a *> r) (6+a) (KE,[h],S q,(4*I+4-Z.of_nat a)%Z).
Proof.
 intros L. assert (M:Read (KE,[h],q,I) Mark (N.of_nat a) (KE,[h],S q,(4*I+4-Z.of_nat a)%Z)).
 { destruct (bres_spec I) as (_ & _ & B). destruct (bres I) as [|[|[|[|u]]]] eqn:EB;[| | | |lia];
     (eapply read_keep;[rewrite EB;reflexivity|reflexivity| |reflexivity|reflexivity|cbn [more plus];rewrite p4_1;lia]);
     unfold Room;rewrite EB;cbn [fee least turn plus length];(split;[lia|]);(split;[lia|]);split;discriminate. }
 unfold Read in M. rewrite Nat2N.id in M. exact M.
Qed.
Definition launch p l G r := cfgR l 2 (regP [0%nat] (wFresh p)) ([S0]^^G *> r).
(* The fresh register uses up its head digit and goes on to a word of the lower half. *)
Lemma cross p G : 1<=p -> 4*Lp p <= G -> let s:=(KE,[1],p,(Ew (wFresh p)-Z.of_nat G)%Z) in exists W g n,
  Rep s W g /\ n+clS s W+N.to_nat g=2+cl KE [0] (wFresh p)+G /\
  forall l r, launch p l G r -[tm]->* cfgS s W l n ([S0]^^(N.to_nat g) *> r).
Proof.
  intros P B s. destruct (fresh_word p P) as (K & NW & L & E).
  destruct (ew_blk p (Lp p-1) ltac:(pose proof (Lp_pos p);lia)) as (Kx & Ex). pose proof (blk_len p (Lp p-1)) as Lx. set (X:=blk p (Lp p-1)) in *. pose proof (Lp_Z p) as F.
  pose proof (word_bounds.cellsW_le X) as C. rewrite Lx in C. assert (Low:3*p+2<=Lp p) by (clear - P;induction P;cbn [Lp];lia).
  destruct (start_train_cross.jump_word false tE [0] [1] (wFresh p) X (N.of_nat G) (Z.to_N (Ew X-(Ew (wFresh p)+p4 (S p)-Z.of_nat G))) (or_introl eq_refl) NW
    eq_refl eq_refl eq_refl K Kx ltac:(congruence) ltac:(unfold Eh;rewrite L,Lx;cbn [hv];lia) (or_intror (or_introl eq_refl))) as (n & N1 & Run).
  cbn [hc] in N1. rewrite Nat2N.id in Run.
  destruct (of_letters KE [1] p (Ew (wFresh p)-Z.of_nat G) X (Z.to_N (Ew X-(Ew (wFresh p)+p4 (S p)-Z.of_nat G)))) as (x & HR & Cx & Ex2);[|lia|].
  { split;[intros Z0;rewrite Z0 in Lx;cbn in Lx;lia|]. split;[exact Lx|]. split;[reflexivity|]. unfold Eh. rewrite Lx. cbn [hv]. lia. }
  exists x,(Z.to_N (Ew X-(Ew (wFresh p)+p4 (S p)-Z.of_nat G))),(n+2). split;[exact HR|split].
  - unfold s. rewrite Ex2,!cl_P by (discriminate || reflexivity). rewrite L,Lx. cbn [hc]. lia.
  - intros l r. unfold launch,s. rewrite Cx. exact (Run l 2 r).
Qed.
(* The gap of the first death falls short of twice 4^(p+1) by a small part of it. *)
Definition first_gap p G := (64*Z.of_nat p+100<=2*p4 (S p)-Z.of_nat G<=p4 (p-2))%Z.
(* The register dies behind the first marker, and the gap that is left is too short for the new one. That one goes on with a value V in
   the middle of its range. *)
Theorem one_descent p G : 40<=p -> first_gap p G -> exists g, let V:=(Ew (wFresh p)-Z.of_nat g)%Z in
  (2*p4 p<=V<=2*p4 p+p4 (p-1) /\ V mod 4=2)%Z /\ forall l r, exists X, (15*p4 p<=2*Z.of_nat X<=20*p4 p)%Z /\
  launch p l G (mk6 *> [S0]^^(6*Lp (p-1)) *> r) -[tm]->* launch p (ls l [2;X]) g r.
Proof.
  intros P (L & U). pose proof (Lp_Z p) as Fp. pose proof (Lp_Z (p-1)) as Fb. pose proof (register_size.fourS p) as F4.
  pose proof (register_size.fourS (p-1)) as F3. pose proof (register_size.fourS (p-2)) as F2. replace (S (p-1)) with p in * by lia. replace (S (p-2)) with (p-1) in F2 by lia.
  pose proof (row_constants.p4_lin (p-2) ltac:(lia)) as Lin.
  destruct (cross p G ltac:(lia) ltac:(lia)) as (W0 & h0 & n0 & HR & N0 & R).
  destruct (fresh_word p ltac:(lia)) as (_ & _ & LW & E). pose proof (fresh_cells p ltac:(lia)) as Cw.
  set (I:=(Ew (wFresh p)-Z.of_nat G)%Z) in *. set (b:=6*Lp (p-1)-(16*p+24)). assert (Gb:6*Lp (p-1)=16*p+24+b) by (unfold b;lia). clearbody b.
  set (F:=(4*I+4-Z.of_nat (16*p+24)-Z.of_nat b)%Z). pose proof (back_cost (S p) ltac:(lia)) as Bk. replace (S p-1) with p in Bk by lia. rewrite (register_size.fourS (S p)) in Bk.
  exists (Z.to_nat (-(F+bk (S p)))). split;[unfold F,I;lia|]. intros l r.
  destruct (reading_step.step_run _ _ _ _ _ _ (exact_mark 1 p I (16*p+24) ltac:(unfold I;lia)) HR l n0 ([S0]^^b *> r)) as (W & g0 & n & M1 & T & C).
  apply (join_gap _ _ _ _ _ _ b) in M1. fold F in M1.
  destruct (backoff KE 1 (S p) F W _ ltac:(lia) M1 ltac:(lia) ltac:(unfold F,I;lia) l n r) as (X & _ & Run & _ & Cost).
  replace (N.to_nat (g0+N.of_nat b)) with (N.to_nat g0+b) in Run,Cost by lia. rewrite zeros_add in Run. replace (S p-1) with p in Run,Cost by lia.
  exists X. split.
  - unfold clS in C,Cost,N0. cbn [kindS] in C,Cost,N0. rewrite !cl_P in Cost,N0 by (try discriminate; reflexivity).
    cbn [hc] in Cost,N0. unfold F,I in Cost. lia.
  - rewrite Gb,zeros_add. eapply evstep_trans;[apply R|]. unfold launch. exact (evstep_trans _ _ _ _ T Run).
Qed.

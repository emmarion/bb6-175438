(* A level starts: the register opens its pair, reads the train and dies, and its size at the exit. *)
From BusyCoq Require Import Individual62.
From Coq Require Import NArith ZArith Lia.
From L3 Require train_step pinch_register.
From L3 Require pair_turn.
From L3 Require Import margin_law merge_token row_visit size_regular.

Import reading_table pair_first register_state size_level margin_law register_residue register_jump list_read token_formula register_end train_step
 merge_token machine_rules register_round register_head register_cells tape_walk sweep_tape row_visit pair_turn sweep_round level_death margin_small.
Local Open Scope nat_scope.
Definition trainExit q p := q+p+2.
Local Open Scope Z_scope.
Definition end_size p := (2*p+tsize p)%nat.
Definition next_size p := (2+end_size p)%nat.
Local Open Scope nat_scope.
Lemma funds_next ka :
 (256*p4 (PK ka)<=p4 (S (next_size (P0K ka))))%Z.
Proof.
 pose proof (compare_p4 (S (S (S (S (PK ka))))) (S (next_size (P0K ka)))
   ltac:(unfold PK,next_size,end_size,tsize;lia)) as T.
 rewrite !(fourS (S _)),fourS in T. lia.
Qed.
Local Open Scope Z_scope.
(* The fee F of a pair is between 21.4 and 23.6 times 4^P, where P is the size of its child. The token has the same size, and the
   room in front of the child is small. Everything that a level needs to know about the start of its pairs follows from this. *)
Lemma pair_fee ka i : (3<=ka)%nat -> (i<=12*ka)%nat -> let a:=p4 (PK ka) in 107*a<=5*pairFee ka i<=118*a /\ tok1 ka i<=24*a /\
 0<=2+room_at ka i<=3*p4 (S (P0K ka)) /\ 2^23*p4 (P0K ka)<=a.
Proof.
 intros K J. set (z:=p4 (P0K ka)).
 pose proof (first_room ka i K J) as I. pose proof (first_room ka 1 K ltac:(lia)) as O. pose proof (GK_S ka 0) as D. pose proof (Lp_Z (P0K ka)) as L.
 pose proof (tok1_15 ka i) as T. pose proof (child_behind_parent.child_price (P0K ka) (price_at ka i)) as C. cbv zeta in T.
 assert (Sq:p4 (PK ka)=16*(z*z)) by (replace (PK ka) with (2+(P0K ka+P0K ka))%nat by (unfold PK;lia);rewrite !p4plus;reflexivity).
 assert (Fz:child_behind_parent.FF (P0K ka)=16*z) by (unfold child_behind_parent.FF;replace (P0K ka+2)%nat with (S (S (P0K ka))) by lia;rewrite !fourS;unfold z;ring).
 pose proof (register_size.compare_p4 10 (P0K ka) ltac:(pose proof (size_costs.P0_ge ka K);lia)) as Zp. change (p4 10) with 1048576 in Zp.
 unfold pairFee. set (f:=child_behind_parent.childPrice _ _) in *. clearbody f. rewrite Fz in *. cbv zeta. rewrite Sq. rewrite fourS in *. fold z in I,O,L,Zp |- *.
 unfold list_read.strength,room_at in *. rewrite LpN_eq in *.
 pose proof (GK_low ka K 0). pose proof (GK_low ka K i). pose proof (dK_pos ka K).
 assert (A:0<=price_at ka i<=z) by (unfold price_at,pK in *;lia).
 pose proof (Z.mul_le_mono_nonneg_l 1048576 z z ltac:(lia) Zp) as Z2. pose proof (Z.mul_le_mono_nonneg_l _ _ z ltac:(lia) (proj2 A)) as Up. pose proof (Z.mul_nonneg_nonneg z _ ltac:(lia) (proj1 A)) as Lo.
 unfold pK in *. lia.
Qed.
(* The value and the cells of an odd register of size P+1 that brings the amount r and the token X. *)
Definition oddValue P r := priceOf P r-2-p4 (S (S P)).
Definition oddMass P r X := Z.of_N X-priceOf P r+4*Z.of_nat (S P)+6.
Definition middle q I := p4 q<=2*I /\ I<=2*p4 q.
Definition firstOdd (q:nat) I : sst := (K1,[0%nat],q,I).
(* The gap and the total mass stay as they are. *)
Theorem odd_register P r X l R c : brings P r X l R c -> holding (firstOdd (S P) (oddValue P r)) (Z.to_nat (oddMass P r X)) l R c.
Proof. intros (C & (x & G & n & Rx & _ & Cn & At) & ->). rewrite At. exists x, G, n. split; [exact Rx|]. split; [|reflexivity]. change (raw_register.clS (firstOdd _ _) x) with (raw_register.clS (raw_register.priced K1 (S P) (priceOf P r)) x). unfold oddMass. lia. Qed.
Local Open Scope nat_scope.
Definition endHeight q p := S (p+q).
(* Both openings read the same pair. Its price lies above one bank, so the register that starts below the pair has the
   head digit 0, and it has a margin. *)
Definition opened p s B := (exists b,margin 5 (p4 (2*p)) K1 1 (2*p+3) b s) /\ lower s /\ (Z.of_nat B<=512*p4 (2*p))%Z.
Lemma opening ka i u : 3<=ka -> i<=1 -> (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 let p:=P0K ka in exists s B,opened p s B /\ forall h l r,exists c,
 input ka (S (S i)) u l (openTrain Short (PbK ka) h r) -[tm]->+ c /\
 holding s B l (train Short (S (S p)) h r) c.
Proof.
 intros H K U p. set (j:=S (S i)).
 destruct (pair_fee ka j H ltac:(unfold j;lia)) as (V & T & Low & Z). set (F:=pairFee ka j) in *.
 assert (E2:p4 (PK ka)=(16*p4 (2*p))%Z) by (replace (PK ka) with (2+2*p) by (unfold PK,p;lia);rewrite p4plus;reflexivity). rewrite E2 in V,T,Z. fold p in Z.
 assert (EQ:S (PK ka)=2*p+3) by (unfold PK,p;lia). assert (E3:p4 (2*p+3)=(64*p4 (2*p))%Z) by (rewrite Nat.add_comm,p4plus;reflexivity).
 assert (P:40<=p) by (unfold p;pose proof (PZ ka);pose proof (lZ ka H);lia). pose proof (row_constants.p4_lin p ltac:(lia)) as Lin.
 unfold PbK in U. rewrite !fourS in U. rewrite fourS in Low. fold p in U,Low.
 set (r0:=(Z.of_nat u-2-room_at ka j-F)%Z). set (I:=oddValue (PK ka) r0).
 assert (EI:I=(-r0-4*p4 (2*p+3)-6*Z.of_nat p-18)%Z).
 { unfold I,oddValue. rewrite (size_costs.priceOf_R _ (size_costs.regP ka H)),fourS,EQ. lia. }
 assert (M:middle (2*p+3) I) by (unfold middle;rewrite EI,E3;unfold r0;lia).
 exists (firstOdd (2*p+3) I),(Z.to_nat (oddMass (PK ka) r0 (Z.to_N (tok1 ka j)))). split;[split;[exists (bres I)|split;[reflexivity|]]|].
 - apply (margin_rate.born 5 _ K1 [0] _ I (p4 (2*p+3)));[lia| |];unfold margin_range.zl,margin_range.Mg,margin_rate.keep;cbn [isV];rewrite ?EI;unfold r0;lia.
 - unfold oddMass. rewrite (size_costs.priceOf_R _ (size_costs.regP ka H)). unfold r0. lia.
 - intros h l r. destruct (proj2 (pair_turn ka H j (list_read.early_fits ka (S j) H ltac:(unfold j;lia))) (Z.of_nat u) r0 l (train Short (S (S p)) h r) ltac:(unfold r0;lia) ltac:(lia)) as (c & Go & C).
   exists c. split;[unfold input;replace (u-2) with (Z.to_nat (Z.of_nat u-2)) by lia;exact Go|]. rewrite <-EQ in M |- *. unfold I in *. rewrite <-EQ in *.
   exact (odd_register (PK ka) r0 _ _ _ c C).
Qed.
(* A regular level reads the pair, the train before it, the gap, one marker and the rear, and dies there. *)
Theorem regular_fall ka h f s B l r c0 : let p:=P0K ka in let e:=next_size p in
 3<=ka -> (p4 (wide p)<=Z.of_nat h<=3*p4 (S (wide p)) /\ Z.of_nat h mod 4=1)%Z -> (power e<=Z.of_nat f)%Z -> opened p s B ->
 holding s B l (train Short (S (S p)) h (train Long (wide p) f r)) c0 -> exists v b,
 (p4 (S e)<=Z.of_nat v<=3*p4 (S e))%Z /\ (Z.of_nat f-power e<=Z.of_nat b<=Z.of_nat f)%Z /\
 c0 -[tm]->* row_visit.ready l ([S0]^^(v-2) *> train Short e b r).
Proof.
 intros p e H (S1 & M1) Pay ((b0 & M) & L & Bs) Hold.
 replace (wide p) with (S (2*p)) in Hold by (unfold wide;lia).
 assert (P:40<=p) by (unfold p;pose proof (PZ ka);pose proof (lZ ka H);lia).
 pose proof (Lp_Z (2*p)) as L2.
 replace (wide p) with (S (2*p)) in S1 by (unfold wide;lia). rewrite !fourS in S1. rewrite fourS in L2.
 pose proof (register_size.compare_p4 4 (2*p) ltac:(lia)) as Big. change (p4 4) with 256%Z in Big.
 pose proof (register_size.compare_p4 p (2*p) ltac:(lia)) as Up. pose proof (fourS p) as Fp.
 destruct (train_step 5 (2*p) K1 1 (2*p+3) b0 s (S (S p)) Short h KV 1 (3+(2*p+3+S (S p))) (rN (N.of_nat h)) ltac:(lia) Big ltac:(discriminate) ltac:(clear - P;lia) M ltac:(clear - S1 Up Big;lia) eq_refl) as (d2 & R2 & N2 & W2).
 replace (rN (N.of_nat h)) with 1 in N2 by (unfold rN;clear - M1;lia).
 set (g:=N.of_nat (6*Lp (2*p))). assert (G2:rN g=2 /\ (4*p4 (2*p)<=Z.of_N g<=8*p4 (2*p))%Z) by (unfold rN,g;clear - L2 Big;lia).
 destruct (read_low 5 (p4 (2*p)) KV 1 (3+(2*p+3+S (S p))) 1 d2 Mark g K1 0 (3+(2*p+3+S (S p))) (4+rN g mod 2) ltac:(lia) Big ltac:(clear;lia) N2 ltac:(clear - G2 Big;lia) eq_refl) as (d3 & R3 & N3 & W3).
 pose proof (reading_step.StepOKL_trans _ _ _ _ _ _ _ R2 R3) as Go. cbv beta in Go. unfold g in Go. rewrite !Nat2N.id in Go.
 destruct (pass_word _ _ _ _ _ _ (train Long (2*p) f r) _ Go Hold) as (c1 & Run1 & Hold1).
 destruct (train_death 5 (2*p) K1 0 (3+(2*p+3+S (S p))) _ d3 (2*p) Long KE 2 _ l f r c1 ltac:(lia) ltac:(clear - P;lia) ltac:(discriminate) ltac:(clear - P;lia)
   N3 (W3 (W2 L)) (fun _=>eq_refl) ltac:(replace (2+(3+(2*p+3+S (S p))+2*p)) with e by (unfold e,next_size,end_size,tsize;lia);exact Pay) Hold1) as (v & b & (V & F) & Run2).
 replace (2+(3+(2*p+3+S (S p))+2*p)) with e in * by (unfold e,next_size,end_size,tsize;lia).
 exists v,b. split;[|split;[exact F|exact (evstep_trans _ _ _ _ Run1 Run2)]].
 split;[exact (proj1 V)|]. pose proof (mass_formula (S (S p))) as Mass. rewrite !fourS in Mass.
 rewrite (fourS e) in V |- *.
 pose proof (register_size.compare_p4 (6+2*p) e ltac:(clear;unfold e,next_size,end_size,tsize;lia)) as Far. rewrite p4plus in Far. change (p4 6) with 4096%Z in Far.
 pose proof (row_constants.p4_lin p ltac:(clear - P;lia)) as Lin.
 change (length (cells Mark)) with 6 in V. change (length (cells Short)) with 14 in V.
 clear - V Bs Mass S1 L2 Far Up P Fp Lin. lia.
Qed.
(* A level without a regular start dies in the gap before that marker. *)
Theorem bounded_drop ka h s B l r c0 : let p:=P0K ka in
 3<=ka -> (2*power (tsize p)<=Z.of_nat h)%Z -> opened p s B -> holding s B l (train Short (S (S p)) h r) c0 -> exists v b,
 (p4 (S (tsize p))<=Z.of_nat v<=3*p4 (S (tsize p)))%Z /\ (p4 (tsize p)<=Z.of_nat b<=Z.of_nat h)%Z /\
 c0 -[tm]->* row_visit.ready l ([S0]^^(v-2) *> train Wide (tsize p) b r).
Proof.
 intros p H D ((b0 & M) & L & Bs) Hold.
 assert (P:40<=p) by (unfold p;pose proof (PZ ka);pose proof (lZ ka H);lia).
 replace (tsize p) with (3+(2*p+3+S (S p))) in * by (unfold tsize;lia). set (e:=3+(2*p+3+S (S p))) in *.
 pose proof (four_pos e) as Ze. assert (Pe:power e=(64*p4 e)%Z) by (unfold power;rewrite Nat.add_comm,p4plus;reflexivity).
 assert (Pay:(power e<=Z.of_nat h)%Z) by (clear - D Pe Ze;lia).
 destruct (train_death 5 (2*p) K1 1 (2*p+3) b0 s (S (S p)) Short KV 3 _ l h r c0 ltac:(lia) ltac:(clear - P;lia) ltac:(discriminate) ltac:(clear - P;lia)
   M L (fun _=>eq_refl) Pay Hold) as (v & b & (Hv & Hb) & Run2). fold e in Hv,Hb.
 exists v,b.
 pose proof (register_size.compare_p4 (6+2*p) e ltac:(unfold e;lia)) as Far. rewrite p4plus in Far. change (p4 6) with 4096%Z in Far.
 split;[rewrite (fourS e) in *;lia|]. split;[lia|exact Run2].
Qed.
(* The register that the opening pair leaves is read exactly up to the word it drops. The next one starts in the middle of its range,
   crosses the train behind it and keeps a margin of a fifth. *)
Theorem first_exit p G : N.to_nat 487<=p -> first_gap p G ->
 exists s B,(margin 5 (p4 (p-3)) K1 1 (2*p+1) 0 s /\ lower s) /\ (Z.of_nat B mod 4=3 /\ Z.of_nat B<=16*p4 p)%Z /\
 forall l r,exists x d,(15*p4 p<=2*Z.of_nat x<=20*p4 p)%Z /\ launch p l G (trainR (dts p) (Db *> r)) -[tm]->* d /\ holding s B (ls l [2;x]) r d.
Proof.
 intros P H. destruct (one_descent p G ltac:(lia) H) as (g & (Vb & V4) & Fall).
 destruct (fresh_word p ltac:(lia)) as (_ & NW & LW & EW).
 pose proof (row_constants.p4_lin (p-3) ltac:(lia)) as Lin.
 assert (Z0:p4 p=(64*p4 (p-3))%Z) by (replace p with (3+(p-3)) at 1 by lia;rewrite p4plus;reflexivity).
 set (V:=(word_value.Ew (word_block.wFresh p)-Z.of_nat g)%Z) in *. replace (p-1) with (2+(p-3)) in Vb by lia. rewrite p4plus in Vb. change (p4 2) with 16%Z in Vb. rewrite fourS in *. set (z:=p4 (p-3)) in *.
 assert (M0:margin 5 z KE 1 p 2 (KE,[0],p,V)).
 { replace 2 with (bres V) by (clear - V4;unfold bres;lia).
   apply (margin_rate.born 5 _ KE [0] _ V (100*z));[lia| |];unfold margin_range.zl,margin_range.Mg,margin_rate.keep;cbn [isV];rewrite Z0;clear - Vb Z0;lia. }
 assert (Z1:(256<=z)%Z) by (clear - Lin P;lia).
 destruct (unit_low 5 (p-3) KE 1 p 2 _ (p-1) ltac:(discriminate) Z1 ltac:(discriminate) ltac:(clear - P;lia) (or_intror eq_refl) M0) as (d1 & T1 & M1 & L1).
 destruct (read_margin 5 z KE 1 (p+(p-1)) 2 d1 Short 0%N ltac:(discriminate) Z1 M1 ltac:(clear - Z1;lia)) as (c0 & J & Go).
 assert (c0=2) by (clear - J;unfold bokP in J;lia). subst c0. destruct (Go _ eq_refl ltac:(clear;cbn;lia)) as (s & R1 & Ms & Ls). clear Go.
 change (margin 5 z K1 1 (2+(p+(p-1))-0) 0 s) in Ms. replace (2+(p+(p-1))-0) with (2*p+1) in Ms by (clear - P;lia).
 pose proof (reading_step.StepOKL_trans _ _ _ _ _ _ _ T1 R1) as End. cbv beta in End. rewrite dts_dtsN in End.
 set (B0:=2+cl KE [0] (word_block.wFresh p)+g). assert (Ev:Eh [0] (word_block.wFresh p)=(V+Z.of_N (N.of_nat g))%Z) by (unfold Eh,V;cbn [hv];clear;lia).
 assert (Eg:2+cl KE [0] (word_block.wFresh p)+N.to_nat (N.of_nat g)=B0) by (rewrite Nat2N.id;reflexivity).
 exists s. eexists. split;[exact (conj Ms (Ls (L1 eq_refl)))|]. split;cycle 1.
 - intros l r. replace (dts p) with (6*Lp (p-1)::dts (p-1)) by (replace p with (S (p-1)) at 3 by (clear - P;lia);reflexivity).
   destruct (Fall l (trainR (dts (p-1)) (Db *> r))) as (x & D & T). exists x.
   destruct (pass_word _ _ _ _ B0 (ls l [2;x]) r _ End
     (holding_word KE [0] p V (word_block.wFresh p) (N.of_nat g) 2 B0 _ _ (conj NW (conj LW (conj eq_refl Ev))) ltac:(unfold V in Vb;clear - Vb Z1 Z0;lia) Eg))
       as (d & Run & Hold).
   exists d. split;[exact D|]. split;[|exact Hold].
   eapply evstep_trans;[exact T|]. refine (eq_ind _ (fun a=>a -[tm]->* d) Run _ _).
   unfold launch. rewrite Nat2N.id. reflexivity.
 - pose proof (mass_formula (p-1)) as Mass. pose proof (fourS (p-1)) as F1. replace (S (p-1)) with p in F1 by (clear - P;lia).
   assert (Eb:(Z.of_nat B0+V=4*p4 p+4*Z.of_nat p+3)%Z).
   { unfold B0. rewrite cl_P,LW by (discriminate || reflexivity). cbn [hc kT tlen tc length]. lia. }
   change (length (cells Short)) with 14. change (N.to_nat 0) with 0.
   clear - Vb V4 Mass F1 Eb Z0 Lin P. lia.
Qed.
(* The parent reads the gap that the first death left in its frame, one marker and the next gap, and dies there. Its value is near the
   middle of its range as well. *)
Theorem back_to_parent ka st x y : 3<=ka -> opening_data (P0K ka) st -> let p:=P0K ka in
 (15*p4 p<=2*Z.of_nat x<=20*p4 p)%Z -> (256*p4 (S p)<=Z.of_nat y)%Z -> forall l r, exists u h,
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\ (Z.of_nat y-64*p4 (S p)<=Z.of_nat h<=Z.of_nat y)%Z /\ (Z.of_nat h mod 4=(Z.of_nat y-2) mod 4)%Z /\
 row_visit.ready (ls (ls l st) [2;x]) ([S0]^^(y-2) *> r) -[tm]->*
 row_visit.ready l ([S0]^^(u-2) *> train Short (S (PbK ka)) h r).
Proof.
 intros K (V & B & Vb & Rw & N10) p X Y l r. change (PbK ka) with (S p) in *. fold p in Vb,Rw,N10.
 assert (P:N.to_nat 487<=p) by (unfold p;pose proof (PZ ka);pose proof (lZ ka K);lia).
 pose proof (row_constants.p4_lin (p-3) ltac:(lia)) as Lin.
 assert (Z0:p4 p=(64*p4 (p-3))%Z) by (replace p with (3+(p-3)) at 1 by lia;rewrite p4plus;reflexivity).
 replace (p-2) with (S (p-3)) in Vb by lia. rewrite !fourS in *. set (z:=p4 (p-3)) in *. set (I0:=(16*p4 p-4-2*V-Z.of_nat (x-2))%Z).
 destruct (fall_early_word.row_rep (S p) 1 _ _ _ (x-2) ltac:(lia) (le_n 1) Rw ltac:(clear - X Lin Z0 P;lia)) as (W & m & g & Rx & _ & Cw & Wk). cbn [List.repeat] in *.
 match type of Rx with raw_register.Rep (_,_,_,?v) _ _ => replace v with I0 in * by (unfold I0;rewrite !fourS;clear;lia) end.
 assert (Mg0:margin 5 z KE 1 (S p) (bres I0) (KE,[0],S p,I0)).
 { apply (margin_rate.born 5 _ KE [0] _ I0 (300*z));[lia| |];unfold margin_range.zl,margin_range.Mg,margin_rate.keep;cbn [isV];unfold I0;rewrite !fourS,Z0;clear - Vb X Z0;lia. }
 assert (Z1:(256<=z)%Z) by (clear - Lin P;lia). assert (exists a,a=6) as [a Ea] by eauto.
 destruct (marker_low 5 z KE 1 (S p) (bres I0) _ (N.of_nat a) ltac:(discriminate) Z1 ltac:(discriminate) Mg0 ltac:(clear - Ea Z1;lia)) as (d & Rd & Md & Ld).
 destruct (pass_word _ _ _ _ _ l ([S0]^^(y-2-a) *> r) _ Rd (ex_intro _ W (ex_intro _ (N.of_nat g) (ex_intro _ m (conj Rx (conj eq_refl eq_refl)))))) as (d1 & Run1 & Hold).
 destruct (register_dies 5 z KE (S (S p)) _ d _ l (y-2-a) r d1 ltac:(discriminate) Z1 Md (Ld eq_refl) ltac:(rewrite !fourS;clear - Y Ea Lin Z0;lia) Hold) as (u & h & (Bu & Bh) & Res & Run2).
 exists u,h. rewrite !fourS in *.
 assert (A:a+3<=y /\ 3<=x) by (clear - X Y Ea Lin Z0 P;lia).
 split;[change (length (cells Mark)) with 6 in Bu;rewrite Nat2N.id in Bu;pose proof (BQ_ge (S (S p))) as Bq;rewrite Nat2N.id in Bu;clear - Bu Bq Cw N10 X Ea Lin Z0 P A;lia|].
 split;[clear - Bh Ea Lin Z0 P A;lia|].
 clear - A Res Wk Run1 Run2. split.
 - destruct (Res (rN_lt _)) as (_ & E). rewrite E. clear - A. unfold rN. lia.
 - eapply evstep_trans;[exact (register_view.walk_return x _ _ ltac:(clear - A;lia))|].
   change (row_visit.ready (ls l st) ([S0]^^(x-2) *> mk6 *> [S0]^^(y-2) *> r) -[tm]->* row_visit.ready l ([S0]^^(u-2) *> train Short (S (S p)) h r)).
   eapply evstep_trans;[apply Wk|]. eapply evstep_trans;[|exact Run2].
   refine (eq_ind _ (fun a0=>a0 -[tm]->* d1) Run1 _ _). rewrite Nat2N.id.
   change (cells Mark) with mk6. rewrite <-zeros_add,Nat2N.id. replace (a+(y-2-a)) with (y-2) by (clear - A;lia). reflexivity.
Qed.
(* A level starts with two falls. The register of the first pair dies in the gap behind the death marker; its parent reads the gap that
   this leaves and dies as well, and the register behind it opens the next pair. The two kinds of level differ only in what lies behind the first gap, so the first death is a premise:
   it leaves y blanks and the tape T, and Left is what is known of them. *)
Theorem parent_falls m (irr:bool) : let ka:=S m+2 in let p:=P0K ka in let i:=if irr then 1 else 0 in
 exists s B,(margin 5 (p4 (p-3)) K1 1 (wide p) 0 s /\ lower s) /\ (Z.of_nat B mod 4=3 /\ Z.of_nat B<=16*p4 p)%Z /\
 forall gd R (Left:nat->side->Prop),
 (forall l c,holding s B l ([S0]^^gd *> R) c -> exists y T,Left y T /\ (256*p4 (S p)<=Z.of_nat y)%Z /\ c -[tm]->* row_visit.ready l ([S0]^^(y-2) *> T)) ->
 exists y T h s' B' c,Left y T /\ (Z.of_nat y-64*p4 (S p)<=Z.of_nat h<=Z.of_nat y /\ Z.of_nat h mod 4=(Z.of_nat y-2) mod 4)%Z /\ opened p s' B' /\
  DthAt m irr gd R -[tm]->+ c /\ holding s' B' (leftFrom ka (i+4) (Lres m)) (train Short (S (S p)) h T) c.
Proof.
 intros ka p i. assert (H:3<=ka) by (unfold ka;lia). assert (I:i<12*ka) by (unfold i;destruct irr;lia).
 destruct (open_pair ka i H I) as (st & G & D & F & Open).
 destruct (first_exit p G ltac:(unfold p;pose proof (PZ ka);pose proof (lZ ka H);lia) F) as (s & B & M & Bs & Go).
 exists s,B. split;[exact M|]. split;[exact Bs|]. intros gd R Left Die.
 destruct (Go (ls (leftFrom ka (i+2) (Lres m)) st) ([S0]^^gd *> R)) as (x & d & X & Run & Hold). destruct (Die _ _ Hold) as (y & T & Lf & Y & Fall).
 destruct (back_to_parent ka st x y H D X Y (leftFrom ka (i+2) (Lres m)) T) as (u & h & Ub & Hb & H4 & Back).
 destruct (opening ka i u H ltac:(unfold i;destruct irr;lia) Ub) as (s' & B' & Op & Next).
 destruct (Next h (leftFrom ka (i+4) (Lres m)) T) as (c & Read & Held). exists y,T,h,s',B',c.
 split;[exact Lf|]. split;[exact (conj Hb H4)|]. split;[exact Op|]. split;[|exact Held]. refine (progress_trans _ _ _ _ _ Read).
 unfold input. replace (S (S i)) with (i+2) by lia. replace (leftFrom ka (i+4)) with (leftFrom ka (i+2+2)) by (f_equal;lia).
 rewrite <-(left_pair ka (i+2) _ H) by (apply list_read.early_fits;unfold i;destruct irr;lia).
 eapply progress_evstep_trans;[|exact (evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ Fall Back))].
 unfold DthAt. cbv zeta. fold ka i. rewrite (left_pair ka i _ H) by (apply list_read.early_fits;lia).
 exact (Open _ (train Short p gd R)).
Qed.

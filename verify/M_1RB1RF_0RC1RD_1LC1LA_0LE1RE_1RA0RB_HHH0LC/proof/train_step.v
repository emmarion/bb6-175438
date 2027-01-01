(* A register with a margin crosses a train, or dies in it, and wakes a frozen word. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require register_end trail_broad.
From L3 Require Import frozen_word margin_law merge_token row_visit size_regular.
Import ListNotations.
Import register_end margin_range register_cells register_residue margin_small trail_broad margin_law register_state reading_table reading_step
 register_end frozen_word machine_rules merge_token frozen_contact_table.
Local Open Scope nat_scope.
Lemma big_price P : 128<=P -> (256<=p4 P)%Z.
Proof.
 intro L. rewrite p4_eq. change 256%Z with (4^4)%Z. apply Z.pow_le_mono_r;lia.
Qed.
(* A whole train. The residue behind it is that of its last gap, 2; an empty one keeps what it was. *)
Lemma dts_res p : forall c,1<=p \/ c=2 -> endRes c (dtsN p)=2.
Proof. induction p as [|p IH];intros c C;[destruct C;[lia|assumption]|]. cbn [dtsN endRes]. rewrite six_res. exact (IH 2 (or_intror eq_refl)). Qed.
Lemma unit_low r P j h q c s p : (1<=r)%Z -> (256<=p4 P)%Z -> j<>KV -> p<=S (S P) -> 1<=p \/ c=2 -> margin r (p4 P) j h q c s ->
 exists d,Train s (dtsN p) d /\ margin r (p4 P) j h (q+p) 2 d /\ (lower s -> lower d).
Proof.
 intros R L J K C F. assert (A:Forall (fun g=>(6<=Z.of_N g<=64*p4 P)%Z) (dtsN p) /\ length (dtsN p)=p).
 { clear - K. induction p as [|p IH];cbn [dtsN length];[split;[constructor|reflexivity]|]. destruct (IH ltac:(lia)) as (A & B). split;[constructor;[exact (six_bound p P ltac:(lia))|exact A]|now rewrite B]. }
 destruct A as (A & B). destruct (train_low r (p4 P) j h (dtsN p) R L J A q c s F) as (d & T & M). rewrite B,(dts_res p c C) in M. exact (ex_intro _ d (conj T M)).
Qed.
(* Between two words the register stands on one of three fronts. F1 and FE
   lie before the end of a word, FE and FV behind it. *)
Inductive front := FE | F1 | FV.
Definition fK fr := match fr with FE=>KE | F1=>K1 | FV=>KV end.
(* The same saved gaps are crossed at either head digit. *)
Definition headDigit fr x := match fr with F1=>1-x | _=>x end.
(* The width w is counted so that the head digit x takes no part: a marker
   adds one cell to w, the end of a word adds two. The size is lag fr x+w. *)
Definition lag fr x := match fr with F1=>0 | FE=>1-x | FV=>2-x end.
Definition frontAt x r Y fr w c s := margin r Y (fK fr) (headDigit fr x) (lag fr x+w) c s.
(* One marker, one cell. On FE and F1 the front stays. On FV the last digit b decides: 0 keeps the front, 2 and 3 lead to FE, and 1 leads to F1,
   where the marker leaves 4 + (g mod 2) instead of g mod 4. *)
Definition markFront fr b := match fr,b with FV,0=>FV | FV,1=>F1 | FV,_=>FE | _,_=>fr end.
Definition markRes fr b g := match fr,b with FV,1=>4+rN g mod 2 | _,_=>rN g end.
Theorem mark_read fr r x X w b g s : x<=1 -> (1<=r)%Z -> (256<=X)%Z -> (6<=Z.of_N g<=64*X)%Z -> (fr=FV -> b<4) -> frontAt x r X fr w b s ->
 exists d,Read s Mark g d /\ frontAt x r X (markFront fr b) (w+1) (markRes fr b g) d.
Proof.
 intros A R Y G B H. unfold frontAt in *.
 destruct fr;cbn [markFront markRes fK headDigit lag] in *.
 1,2: rewrite Nat.add_assoc,Nat.add_1_r;refine (let '(ex_intro _ d (conj V (conj M _))):=marker_low r X _ _ _ b s g R Y _ H G in ex_intro _ d (conj V M));discriminate.
 specialize (B eq_refl).
 edestruct (read_low r X KV x (2-x+w) b s Mark g) as (d & V & M & _);[exact R|exact Y|exact B|exact H|exact G| |exact (ex_intro _ d (conj V M))].
 destruct x as [|[|x]],b as [|[|[|[|b]]]];try lia;unfold after,sizeOf;cbn [reads kind turn more headOf restOf];do 3 f_equal;cbn;lia.
Qed.
(* A whole train, from any front with any last digit. Its first markers bring FV to FE, or to F1 from the last digit 1; then the front stays. A train of one marker
   does this only from the last digits 2 and 3. *)
Definition trainFront fr b := match fr,b with F1,_ | FV,1 => F1 | _,_ => FE end.
Theorem train_front r P x K : x<=1 -> (1<=r)%Z -> (256<=p4 P)%Z -> forall fr w b s,1<=K<=S (S P) -> (fr=FV -> b<4 /\ (b<2 -> 2<=K)) -> frontAt x r (p4 P) fr w b s ->
 exists d,Train s (dtsN K) d /\ frontAt x r (p4 P) (trainFront fr b) (w+K) 2 d.
Proof.
 intros X R Y. induction K as [|K IH];intros fr w b s Kb B H;[lia|].
 assert (Plain:fr<>FV -> exists d,Train s (dtsN (S K)) d /\ frontAt x r (p4 P) fr (w+S K) 2 d).
 { intro N. unfold frontAt in *. destruct (unit_low r P (fK fr) _ _ b s (S K) R Y ltac:(destruct fr;[discriminate..|contradiction]) ltac:(lia) ltac:(left;lia) H) as (d & T & M & _).
   exists d. rewrite Nat.add_assoc. exact (conj T M). }
 destruct fr;[exact (Plain ltac:(discriminate))..|]. clear Plain. destruct (B eq_refl) as (B4 & K2).
 destruct (mark_read FV r x (p4 P) w b (6*register_jump.LpN K)%N s X R Y (six_bound K P ltac:(lia)) (fun _=>B4) H) as (a & V & M).
 destruct K as [|K].
 - exists a. split;[exact (train_one _ _ _ V)|]. destruct b as [|[|[|[|b]]]];try lia;cbn [markFront markRes] in M;rewrite six_res in M;exact M.
 - destruct (IH (markFront FV b) (w+1) (markRes FV b (6*register_jump.LpN (S K))) a ltac:(lia) ltac:(destruct b as [|[|[|[|b]]]];try lia;cbn [markFront markRes];rewrite ?six_res;intro E;first [discriminate E|lia]) M) as (d & T & N).
   exists d. split;[exact (train_cons _ _ _ _ _ V T)|]. replace (w+S (S K)) with (w+1+S K) by lia.
   destruct b as [|[|[|[|b]]]];try lia;cbn [markFront markRes trainFront] in N|-*;rewrite ?six_res in N;exact N.
Qed.
Local Open Scope Z_scope.
(* A train with the word E behind it and g blanks is one step of a register with a margin. *)
Theorem train_step r P k h q b s p E g k' h' q' b' : 1<=r -> 256<=p4 P -> k<>KV -> (1<=p<=S (S P))%nat -> margin r (p4 P) k h q b s ->
 6<=Z.of_nat g<=64*p4 P -> after (k,h,(q+p)%nat,2%nat) E (N.of_nat g)=Some (k',h',q',b') ->
 exists d,reading_step.StepOKL s (train E p g) (trainMass p+(length (cells E)+g)) d /\ margin r (p4 P) k' h' q' b' d /\ (lower s -> lower d).
Proof.
 intros R Big K Pp M G Aft.
 destruct (unit_low r P k h q b s p R Big K (proj2 Pp) (or_introl (proj1 Pp)) M) as (d & T & Md & Ld).
 destruct (read_low r (p4 P) k h (q+p) 2%nat d E (N.of_nat g) _ _ _ _ R Big ltac:(clear;lia) Md ltac:(rewrite nat_N_Z;exact G) Aft) as (d2 & Rd & M2 & L2).
 exists d2. split;[|exact (conj M2 (fun L=>L2 (Ld L)))].
 pose proof (reading_step.StepOKL_trans _ _ _ _ _ _ _ T Rd) as End.
 cbv beta in End. rewrite register_state.dts_dtsN,Nat2N.id in End. exact End.
Qed.
(* A register with the head digit 0 and a margin dies in the gap. The counter that it leaves has the size of its whole range. *)
Theorem register_dies r X k q b s B l f r0 c : 1<=r -> 256<=X -> margin r X k 1 q b s -> lower s -> 12*p4 q<=Z.of_nat f -> holding s B l ([S0]^^f *> r0) c ->
 exists y g,(p4 (S q)<=Z.of_nat y<=Z.of_nat B+8*p4 q-BQ q /\ Z.of_nat f-12*p4 q<=Z.of_nat g<=Z.of_nat f) /\
 ((b<4)%nat -> Z.of_nat y mod 4=(Z.of_nat B-Z.of_nat b+tofs k) mod 4 /\ Z.of_nat g mod 4=(Z.of_nat f+Z.of_nat b) mod 4) /\
 c -[tm]->* row_visit.ready l ([S0]^^(y-2) *> train (endBy k) q g r0).
Proof.
 intros R Big M L Pay (X0 & N & j & RX & Sum & ->).
 destruct (open_any r X _ _ _ _ _ R Big M) as (Hd & V & m & -> & Len & Res & Mg2 & Q2 & Bm & _).
 destruct Hd as [|x [|]];try discriminate Len. cbn in L. subst x. destruct Mg2 as (_ & Low). change (Z.of_nat 0) with 0 in Low. pose proof (BQ_ge q) as Ge.
 pose proof (Lp_Z (q-1)) as Lq. replace (S (q-1)) with q in Lq by (clear - Q2;lia).
 set (need:=endNeed (k,[0%nat],q,V)). assert (Price:V<=need<=12*p4 q) by (unfold need,endNeed;rewrite fourS;clear - Low Bm Ge Lq;lia).
 destruct (gap_end (k,[0%nat],q,V) X0 N f ltac:(split;[exact Q2|cbn [length];pose proof (four_pos (S q)) as Ps;clear - Low Bm Ge Ps;lia]) RX
   ltac:(clear - Price Pay Low Bm Ge;exact (Z.le_trans _ _ _ (proj2 Price) Pay)) l j r0) as (y0 & Step & Out).
 rewrite register_end.end_train in Step by exact Q2. fold need in Step. cbn [endGap length] in Out.
 set (y:=(2+y0)%nat) in *. assert (Ey:Z.of_nat y=Z.of_nat y0+2) by (unfold y;clear;lia). replace y0 with (y-2)%nat in Step by (unfold y;clear;lia). clearbody y.
 exists y,(Z.to_nat (Z.of_nat f-need)). split;[|split].
 - assert (Tof:-4<=tofs k<=1) by (clear;destruct k;cbn [tofs];lia). rewrite (fourS q) in *. clear - Out Ey Tof Low Bm Ge Price Sum Pay Q2. lia.
 - intro B4. assert (E:(V+Z.of_nat b) mod 4=0) by (clear - Res B4;unfold bokP,bres in Res;lia).
   unfold need,endNeed in *. rewrite (fourS q) in *. clear - E Ey Out Sum Price Pay. lia.
 - exact (progress_evstep _ _ _ Step).
Qed.
(* A register that runs over a complete train, reads the word E behind it and dies in the gap. If it has a margin and starts
   in the lower half of its range, it still is there after both, so the counter that it leaves has the size of the whole range. *)
Theorem train_death r P k h q b s p E k' a B l f r0 c : let e:=(a+(q+p))%nat in
 1<=r -> (4<=P)%nat -> k<>KV -> (3<=p<=S (S P))%nat -> margin r (p4 P) k h q b s -> lower s ->
 (forall g,after (k,h,(q+p)%nat,2%nat) E g=Some (k',1%nat,e,register_residue.rN g)) -> power e<=Z.of_nat f ->
 holding s B l (train E p f r0) c ->
 exists y b,(p4 (S e)<=Z.of_nat y<=Z.of_nat B+9*p4 e /\ Z.of_nat f-power e<=Z.of_nat b<=Z.of_nat f) /\
 c -[tm]->* row_visit.ready l ([S0]^^(y-2) *> train (endBy k') e b r0).
Proof.
 intros e R P4 K Pp M L Aft Pay H. set (z:=(q+p)%nat) in *. pose proof (BQ_ge e) as Ge.
 pose proof (compare_p4 4 P ltac:(lia)) as Big. change (p4 4) with 256 in Big.
 destruct (train_step r P k h q b s p E 8%nat _ _ _ _ R Big K ltac:(lia) M ltac:(lia) (Aft _)) as (d2 & End & M2 & L2).
 destruct (open_any r (p4 P) _ _ _ _ _ R Big M) as (_ & _ & _ & _ & _ & _ & _ & Q2 & _).
 pose proof (compare_p4 (S p) e ltac:(unfold e,z;clear - Q2;lia)) as Cmp. rewrite fourS in Cmp. pose proof (four_pos p) as Pos.
 assert (Pw:power e=64*p4 e) by (unfold power;rewrite Nat.add_comm,p4plus;reflexivity).
 replace f with (8+(f-8))%nat in H by (clear - Pay Pw Cmp Pos;lia). rewrite train_zeros in H.
 destruct (pass_word _ _ _ _ _ _ ([S0]^^(f-8) *> r0) _ End H) as (c2 & P2 & H2).
 destruct (register_dies r (p4 P) k' e _ d2 _ l (f-8) r0 c2 R Big M2 (L2 L) ltac:(clear - Pay Pw Cmp Pos;lia) H2) as (y & g & (Y & G) & _ & Run).
 exists y,g. split;[|exact (evstep_trans _ _ _ _ P2 Run)]. split;[|clear - G Pw Cmp Pos;lia].
 pose proof (mass_formula p) as Mass.
 assert (L16:(length (cells E)<=16)%nat) by (clear;destruct E;cbn;lia). pose proof (row_constants.p4_lin e ltac:(unfold e,z;clear - Pp Q2;lia)) as Lin.
 assert (Pe:(p<=e)%nat) by (unfold e,z;clear;lia). clear - Y Mass Ge L16 Cmp Lin Pe. lia.
Qed.
(* The sibling without a head. A register that crosses a train and loses its head at the word behind it freezes in the gap.
   What it has read is given by one number V, from 1/(2r) of its range up to the lower half: the count and the gap that is left follow from V. *)
Theorem train_return r P k h q b s p E k' z B l f R c :
 1<=r -> 256<=p4 P -> k<>KV -> (1<=p<=S (S P))%nat -> margin r (p4 P) k h q b s -> lower s ->
 (forall g,after (k,h,(q+p)%nat,2%nat) E g=Some (k',0%nat,z,register_residue.rN g)) -> 8+3*p4 z<=Z.of_nat f ->
 holding s B l (train E p f R) c ->
 exists V y g,(p4 z<=r*V /\ V<=2*p4 z+8 /\ V mod 4=0) /\ c -[tm]->+ row_visit.ready l ([S0]^^y *> endTail (k',[],z,V) ([S0]^^g *> R)) /\
 Z.of_nat g=Z.of_nat f-endNeed (k',[],z,V) /\ Z.of_nat y=Z.of_nat (B+(trainMass p+length (cells E)))+endGap (k',[],z,V).
Proof.
 intros Rp Big K1 Pp M L Aft Room H.
 destruct (train_step r P k h q b s p E 8%nat _ _ _ _ Rp Big K1 Pp M ltac:(clear - Big;lia) (Aft _)) as (d & T & Md & Ld).
 destruct (open_any r (p4 P) _ _ _ _ _ Rp Big Md) as (Hd & I & m & -> & Len & Res & Mg2 & Z2 & Bm & Bal).
 destruct Hd;[|discriminate Len]. specialize (Ld L). cbn [lower Mg] in Ld,Mg2. pose proof (BQ_ge z) as Gz. pose proof (four_pos z) as Pz.
 assert (Low:p4 z<=r*I).
 { unfold margin_rate.dn,margin_rate.nu,margin_range.zl in Bal. pose proof (margin_rate.keep_nn k' (p4 P) ltac:(clear - Big;lia)) as Kn.
   assert (mI:m<=I) by (clear - Mg2 Pz;lia). clear - Bal Kn Rp Pz mI. nia. }
 assert (I4:I mod 4=0) by (unfold register_residue.rN,bokP,bres in Res;clear - Res;lia).
 pose proof (visit_landing.Tthr_range z) as Cw.
 assert (Z5:(5<=z)%nat) by (destruct (Nat.le_gt_cases z 4) as [C|C];[pose proof (compare_p4 z 4 C) as C4;change (p4 4) with 256 in C4;clear - C4 Mg2 Bm Gz|clear - C];lia).
 pose proof (row_constants.p4_lin z Z5) as Lin.
 replace f with (8+(f-8))%nat in H by (clear - Room Pz;lia). rewrite train_zeros in H.
 destruct (pass_word _ _ _ _ _ _ ([S0]^^(f-8) *> R) _ T H) as (c1 & R1 & (Y & N & t & RX & Sum & ->)).
 assert (Need:endNeed (k',[],z,I)<=Z.of_nat (f-8)) by (cbn [endNeed];clear - Ld Cw Lin Room Z5;lia).
 destruct (gap_end (k',[],z,I) Y N (f-8) ltac:(split;[exact Z2|cbn [length];clear - Mg2 Bm Gz Pz;lia]) RX Need l t R) as (y & End & Count).
 exists (I+8),y. eexists. split;[|split;[exact (evstep_progress_trans _ _ _ _ R1 End)|]].
 - split;[clear - Low Rp;nia|]. split;[clear - Ld;lia|clear - I4;lia].
 - cbn [endNeed endGap length] in *. split;[clear - Need Room Pz;lia|clear - Count Sum;lia].
Qed.
Local Open Scope nat_scope.
Local Opaque BQ.
(* A frozen word of size p is read from any front in three steps: the contact, a row t of the table frozen_contact_table, the train that it leaves, and the gap
   behind. The row gives everything: where it leaves the register, and how many cells it adds to the width. The last digit at the entry has to be one that
   the row accepts, and that at the exit is the one of the gap. The reserve may be raised, and the scale changed, before the gap is read (Up). *)
Definition sourceF t := match t with FromE => FE | FromOdd | FromEven => F1 | _ => FV end.
Definition leaveF t := match t with FromOdd => FV | _ => F1 end.
Definition growF t := match t with FromE | FromV2 | FromV3 => 3 | _ => 2 end.
Theorem read_frozen r r' P Y t x v b p s g : let u:=train_size t p in let n:=wakeNeed u p in let h:=headDigit (sourceF t) x in let q:=sizeOf (contact t) h (lag (sourceF t) x+v) in
 x<=1 -> (1<=r)%Z -> (1<=r')%Z -> 128<=P -> (256<=Y)%Z -> 1<=u<=S P ->
 (Z.of_N (6*register_jump.LpN u)+40<=32*p4 P)%Z -> charge p u g -> (6<=Z.of_N (g-n)<=64*Y)%Z -> (forall d,bokP b d -> accepts t d) ->
 (forall k j a,margin r (p4 P) k j (q+u) 2 a -> margin r' Y k j (q+u) 2 a) ->
 frontAt x r (p4 P) (sourceF t) v b s ->
 exists a,reads_word s p g a /\ frontAt x r' Y (leaveF t) (v+p+growF t) (rN (g-n)) a.
Proof.
 intros u n h q X R R' L Y0 U Sc G Gp C Up H.
 pose proof (contact_residue t b u C) as V0. fold u in V0. rewrite room_Z in V0,Sc.
 assert (Rm:8<=6*register_round.Lp u) by (pose proof (register_climb.Lp_ge u);lia).
 destruct (contact_margin r _ t h (lag (sourceF t) x+v) b s _ _ R (big_price P L) ltac:(destruct t;exact H) Rm ltac:(destruct (isV (sourceK t));lia) V0) as (a & E & M & _).
 destruct (unit_low r P (kind (contact t)) _ q (nextB t) a u R (big_price P L) ltac:(destruct t;discriminate) ltac:(clear - U;lia) (or_introl (proj1 U)) M) as (d & V & Last & _).
 destruct (read_low r' Y _ _ (q+u) 2 d Short (g-n)%N (fK (leaveF t)) (headDigit (leaveF t) x) (lag (leaveF t) x+(v+p+growF t)) (rN (g-n)) R' Y0
   ltac:(lia) (Up _ _ _ Last) Gp ltac:(unfold q,h,u in *;clear - X U;destruct t,x as [|[|x]];try lia;cbn in U |- *;do 3 f_equal;lia)) as (y & O & End & _).
 exists y. exact (conj (frozen_contact.frozen_wakes _ _ _ _ _ _ _ G E V O) End).
Qed.
Local Transparent BQ.
Local Open Scope Z_scope.

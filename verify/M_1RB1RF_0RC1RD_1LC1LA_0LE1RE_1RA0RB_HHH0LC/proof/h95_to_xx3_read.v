(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand b2_to_s3_walk d0_to_e18_cycle e111_conv_to_int e122_to_i44_rear e131_to_f79_base e134_to_i06_rear
 e17_to_e54_endl e237_to_xx0_contact e35_to_e702_origin e445_to_i49_final e478_to_e478_gen e556_to_i44_tape e724_to_xv5_poly exi_to_xx3_fit
 f80_to_xv9_deep e126_to_e402_gate e112_to_e216_room e318_to_i23_rows e331_to_e709_stage.
From L3 Require lin3e105_skel lin3e707_cost lin3e93_sweep lin3h94_tail lin3xt6_route.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3ya4_miss1.
(* Both head digits read the same older word and paid train.
   The slot may consist of a marker alone, a train, or either followed
   by the older word. The same rule also reads a paid root's last slot. *)
Import lin3b2_rle lin3e20_zone lin3e105_skel lin3e111_marg lin3e525_tick lin3e714_train lin3e93_sweep lin3f27_link lin3i03_meter.
Local Opaque p4 BQ.
Import lin3e707_cost lin3e729_slots lin3exi_bottom lin3v23_word lin3f23_read.
(* At a marker or train end only the front, residue and optional
   older word remain. This also handles a descent ending in KV. *)
Definition wordFront fr (b:option N) :=
 match b with None=>fr | Some _=>behindWord fr end.
Definition wordWidth fr P (b:option N) := match b with None=>0 | Some _=>wordGrowth fr 1 P end.
(* A slot is entered at F1 or FE. FV is brought back to FE by the first marker. *)
Definition afterSlot fr (v:lin3e257_budget.slot) :=
 let '(_,a,b):=v in wordFront (match a with Some _=>behindTrain fr | None=>settled fr end) b.
(* A slot ends in one unit: its gap, or a fee behind the marker of a
   six-gap. The unit has the size of a fee, and its residue tells whether
   an older word b follows. *)
(* A unit that has no word yet will be merged into one, and so it is deep.
   A bare gap has another 64 X to pay for the crossing. A visit keeps
   these bounds (lin3w12_rowg.slot_next): they need no fact about the row. *)
Definition unitFloor P (b:option N) := match b with None=>(2*p4 (Pnx P))%Z | Some _=>p4 P end.
Definition unitOK P (g:N) b := (unitFloor P b<=Z.of_N g<=64*p4 (Pnx P))%Z /\ lin3xt2_read.wordAt P (rN g) b.
Definition slotOK P (v:lin3e257_budget.slot) :=
 let '(G,a,b):=v in match a with
 | None=>(unitFloor P b+64*p4 P+4<=Z.of_N G)%Z /\ unitOK P G b
 | Some y=>G=sixGap P /\ unitOK P y b end.
Lemma unit_low P b : (p4 P<=unitFloor P b)%Z.
Proof.
 destruct b;[exact (Z.le_refl _)|]. pose proof (lin3e216_room.compare_p4 P (Pnx P) ltac:(unfold Pnx;lia)).
 pose proof (lin3f27_link.p4_nonneg P). cbn [unitFloor]. lia.
Qed.
(* What the register needs to read a slot. *)
Definition slotSeen P (v:lin3e257_budget.slot) :=
 let '(G,a,b):=v in match a with
 | None=>(p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z /\ lin3xt2_read.wordAt P (rN G) b
 | Some y=>G=sixGap P /\ (p4 P<=Z.of_N y<=64*p4 (Pnx P))%Z /\ lin3xt2_read.wordAt P (rN y) b end.
Lemma slot_size P v : slotOK P v -> slotSeen P v.
Proof.
 destruct v as [[G a] b]. pose proof (unit_low P b). destruct a as [y|];cbn [slotOK slotSeen];unfold unitOK.
 - intros (E & (A & B) & W). split;[exact E|]. split;[lia|exact W].
 - intros (_ & (A & B) & W). split;[lia|exact W].
Qed.
(* A slot can be read from every front. The exit front F depends only on the front that the first marker leaves. *)
Definition bothRead lo hi Rm P (S0:list run->list run) (F:front->front) : Prop := forall fr x,x<=1 ->
 lin3xu3_core.readFrom lo hi Rm x P fr (F (settled fr)) S0.
Lemma both_more lo lo' hi hi' Rm Rm' P S0 F : bothRead lo hi Rm P S0 F -> lo'<=lo -> hi<=hi' -> Rm<=Rm' -> bothRead lo' hi' Rm' P S0 F.
Proof.
 intros Rd L H M fr x X w s Lo Hi At. destruct (Rd fr x X w s Lo ltac:(lia) At) as (o & l & e & y & S1 & A & Y & D).
 exists o,l,e,y. split;[exact S1|]. split;[exact A|]. split;[lia|exact D].
Qed.
(* Saved markers take one cell each from every front. The first brings FV
   back to FE, and no last digit of a marker is asked. *)
Lemma enter_markers fr x P gs w s : x<=1 -> 128<=P -> Forall (lin3e714_train.ranged P) gs -> w+length gs+1<=limit P -> standsAt x P fr w s ->
 exists o l e g,StepM s o l e /\ settled g=settled fr /\ standsAt x P g (w+length gs) e /\ forall T,den (trailRuns gs T) 0inf=o (den T 0inf).
Proof.
 intros X L G Lim H. destruct gs as [|g gs].
 { do 2 eexists. exists s,fr. split;[exact (lin3f79_base.StepOKL_id s)|]. rewrite Nat.add_0_r. repeat (split;[first [reflexivity|exact H]|]). reflexivity. }
 destruct (block_read fr (Z.of_nat P) x (p4 P) (p4 P) w (g::gs) s X ltac:(lia) (lin3e714_train.big_price P L) ltac:(discriminate) G
   (small_cost P (lag (settled fr) x+w+length (g::gs)) L ltac:(unfold limit in Lim;destruct fr;cbn [settled lag];lia)) H) as (b & e & Run & M).
 do 2 eexists. exists e,(settled fr). split;[exact Run|]. split;[apply settled_twice|]. split;[eexists;split;[|exact M];destruct fr;discriminate|].
 intro T. rewrite trailRuns_den,lin3e331_unit.markers. reflexivity.
Qed.
Lemma both_markers lo hi Rm P gs S0 F : 128<=P -> Forall (lin3e714_train.ranged P) gs -> 1<=Rm -> bothRead lo hi Rm P S0 F ->
 bothRead (lo+length gs) (hi+length gs) (Rm+length gs) P (fun T=>trailRuns gs (S0 T)) F.
Proof.
 intros L G R1 Read fr x X w s Q U H.
 destruct (enter_markers fr x P gs w s X L G ltac:(lia) H) as (o1 & l1 & a & g & Run & Same & In & D1).
 destruct (Read g x X (w+length gs) a ltac:(lia) ltac:(lia) In) as (o & l & e & y & Last & M & Y & D). rewrite Same in M.
 do 2 eexists. exists e,y. split;[exact (StepM_trans _ _ _ _ _ _ _ Run Last)|].
 split;[exact M|]. split;[lia|]. intro T. rewrite D1,D. reflexivity.
Qed.
(* What a visit owes for the slot it leaves: the exit front, and a growth
   between one and four passes. The exact growth is never asked. *)
Definition visitRead P := bothRead (P+3) (4*P+13) (4*P+13) P.
(* A bare gap takes one cell. A fee or an older word takes a whole pass. *)
Definition slotLow P (v:lin3e257_budget.slot) :=
 let '(_,a,b):=v in match a,b with None,None => 1 | _,_ => P+3 end.
(* Behind every unit the optional older word w is read by this one law. *)
Lemma unit_word {fr x r Rm P S0 f n} b lo hi Rm' :
 unitRead fr x r Rm P S0 f n -> x<=1 -> 128<=P -> lin3xt2_read.wordAt P r b -> Rm<=Rm' -> n+2<=Rm' ->
 lo<=n+wordWidth f P b<=hi ->
 lin3xu3_core.readFrom lo hi Rm' x P fr (wordFront f b) (fun T=>S0 (runsB P b T)).
Proof.
 intros Read X L W Le N B w s Q U H.
 destruct (Read w s Q ltac:(lia) H) as (o1 & l1 & d & S1 & M & D1).
 destruct b as [g|];cbn [lin3xt2_read.wordAt wordFront wordWidth] in *.
 - destruct W as (-> & Pb & Ch & Rb). pose proof (lag_le f x) as Lg.
   assert (Paid:paid (rowOf f 1) P g 3) by (rewrite <-Rb;exact (price_paid (rowOf f 1) P g L Ch Pb ltac:(destruct f;discriminate))).
   destruct (older_word f x (Z.of_nat (Pnx P)) (Z.of_nat (Pnx P)) P (Pnx P) (w+n) 1 d g 3 X ltac:(unfold Pnx;lia) ltac:(unfold Pnx;lia) L ltac:(unfold Pnx;lia)
     ltac:(lia) ltac:(tauto) Paid (fun _ _ _ _ _ A=>A) M) as (e & S2 & E).
   do 2 eexists. exists e,(w+n+wordGrowth f 1 P). split;[exact (StepM_trans _ _ _ _ _ _ _ S1 S2)|]. split;[exact (ex_intro _ 3 (conj (fun _=>eq_refl) E))|].
   split;[lia|]. intro T. rewrite D1,lin3h97_link.frozen_view. reflexivity.
 - subst r. exists o1,l1,d,(w+n). split;[exact S1|]. split;[exact (ex_intro _ 3 (conj (fun _=>eq_refl) M))|]. split;[lia|exact D1].
Qed.
Theorem slot_both P v : 128<=P -> slotSeen P v ->
 bothRead (slotLow P v) (3*P+9) (3*P+12) P (slotRuns P v) (fun fr=>afterSlot fr v).
Proof.
 intros L W fr x X. destruct v as [[G a] b]. cbn [afterSlot]. rewrite settled_twice. destruct a as [y|].
 - destruct W as (-> & Price & Last).
   assert (Fit:(p4 P<=Z.of_N (sixGap P)<=64*p4 (Pnx P))%Z).
   { pose proof (lin3e216_room.compare_p4 P (Pnx P) ltac:(unfold Pnx;lia)) as Mono.
     pose proof (lin3f23_read.six_ranged P L) as Six. unfold ranged in Six. lia. }
   replace (behindTrain (settled fr)) with (behindTrain fr) by (destruct fr;reflexivity).
   refine (unit_word b _ _ _ (lead_read fr x P (p4 P) [sixGap P] P y X L (fun j=>small_cost P j L) ltac:(discriminate)
     (Forall_cons _ Fit (Forall_nil _)) (fun _=>lin3e111_int.six_res P) ltac:(lia) Price) X L Last _ _ _);cbn [length].
   3: destruct fr,b;cbn [slotLow behindTrain wordWidth];unfold wordGrowth.
   all: lia.
 - refine (unit_word b _ _ _ (lin3xx3_fit.marks_unit fr x P (p4 P) [G] _ X L (fun j=>small_cost P j L) ltac:(discriminate)
     (Forall_cons _ (proj1 W) (Forall_nil _)) (fun _=>eq_refl)) X L (proj2 W) _ _ _);cbn [length].
   3: destruct fr,b;cbn [slotLow settled wordWidth];unfold wordGrowth.
   all: lia.
Qed.
End lin3ya4_miss1.

Module lin3xx3_read.
(* a unit marker is above any floor 4^f (lin3xx3_fit.floorOK).  Both entry paths read the same two trains. *)
Import lin3e126_read lin3f79_train lin3e20_zone lin3e35_hcr lin3e105_skel lin3e525_tick lin3e714_train lin3e93_sweep.
Local Notation fitF := lin3xx3_fit.fitF.
Lemma six_fit P f j : lin3xx3_fit.floorOK P f -> S f<=S j -> j<=P -> fitF P f (sixGap j).
Proof.
 intros Fo Lo Hi. pose proof (proj1 (lin3xx3_fit.floor_size P f Fo)) as C. unfold lin3xx3_fit.fitF. rewrite lin3xe3_bottom.six_val. pose proof (pow4_L j) as E.
 rewrite <-p4_eq,lin3e93_sweep.fourS in E.
 pose proof (lin3e216_room.compare_p4 f j ltac:(lia)) as A. pose proof (lin3e216_room.compare_p4 j (Pnx P) ltac:(unfold Pnx;lia)) as B.
 clear - A B C E;lia.
Qed.
Import lin3e17_val lin3e51_sweepv lin3f27_link lin3f23_read.
Local Opaque p4.
(* The train of a slot or a trail: its floor pays for every marker. *)
Theorem payment fr P f x w c n g mg s : lin3xx3_fit.floorOK P f -> f+1<=n<=P -> fitF P f g -> x<=1 -> (1<=mg)%Z -> lag fr x+w+n<=limit P ->
 c=2 \/ fr=F1 /\ c=4 -> frontAt x mg (p4 (Pnx P)) fr w c s ->
 exists e,Obj s (OA (dtsN n) g) e /\ frontAt x mg (p4 (Pnx P)) (behindTrain fr) (w+n+2) (rN g) e.
Proof.
 intros Fo N G X R U C H. pose proof Fo as (Big & F & _). assert (E:lag (settled fr) x+w+n<=limit P) by (destruct fr;cbn [settled lag] in *;lia).
 pose proof (lin3xx3_fit.cost_f P f _ Fo E) as Ce. pose proof (lin3xx3_fit.cost_f P f (lag fr x+w) Fo ltac:(lia)) as Cw.
 pose proof (proj1 (six_fit P f (n-1) Fo ltac:(lia) ltac:(lia))) as Six. destruct G as (G1 & G2).
 exact (train_read fr mg mg x (Pnx P) (Pnx P) w c n g s [] s X R R ltac:(unfold Pnx;lia) ltac:(unfold Pnx;lia) ltac:(unfold Pnx;lia) C (fun _=>Z.le_trans _ _ _ Cw Six)
   (fun _ _ _ A=>A) (conj (Z.le_trans _ _ _ Ce G1) G2) (train_nil s) H).
Qed.
Import lin3e718_object lin3i03_meter.
(* Two trains end at FV from every front. *)
Theorem two_trains P f K n gs (r0 fee:N) b :
 lin3xx3_fit.floorOK P f -> gs<>[] ->
 Forall (fitF P f) gs -> (forall c,lin3e714_step.endRes c gs=2) ->
 1<=K<=2*P -> f+1<=n<=P -> length gs+K+n=2*P+2 ->
 fitF P f r0 -> rN r0=2 -> fitF P f fee -> lin3xt2_read.wordAt P (rN fee) b ->
 lin3ya4_miss1.visitRead P (fun T=>trailRuns gs (runsA K (Some r0) (runsA n (Some fee) (runsB P b T))))
  (fun _=>lin3ya4_miss1.wordFront FV b).
Proof.
 intros Fo Ne Fit Last Kb Nb Sum Rf Rr Fe W fr x X. pose proof Fo as (Big & _). assert (L:128<=P) by lia.
 assert (Read:lin3exi_bottom.unitRead fr x (rN fee) (4*P+13) P (fun T=>trailRuns gs (runsA K (Some r0) (runsA n (Some fee) T))) FV (2*P+6)).
 { intros w s Q Lim H.
   destruct (lin3exi_bottom.lead_read fr x P (p4 f) gs K r0 X L (fun y=>lin3xx3_fit.cost_f _ _ y Fo) Ne
     Fit Last ltac:(lia) Rf w s Q ltac:(lia) H) as (o & l & a & V & M & D). rewrite Rr in M. pose proof (lag_le (behindTrain fr) x) as Lg.
   destruct (payment (behindTrain fr) P f x (w+(length gs+K+2)) 2 n fee (Z.of_nat (Pnx P)) a Fo Nb Fe X ltac:(unfold Pnx;lia) ltac:(lia) (or_introl eq_refl) M) as (e & E & A).
   do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ V E)|]. split.
   - replace (w+(2*P+6)) with (w+(length gs+K+2)+n+2) by lia. destruct fr;exact A.
   - intro T. rewrite D. f_equal. exact (view_unit [] n fee T). }
 refine (lin3ya4_miss1.unit_word b _ _ _ Read X L W (le_n _) _ _);destruct b;cbn [lin3ya4_miss1.wordWidth];unfold lin3v23_word.wordGrowth;lia.
Qed.
End lin3xx3_read.

(* lin3ze2_plain, by hand (stage lin3ze2): THE CHILD READS THE SLOTS OF AN UNPAID ROW BELOW AP, ONE BEFORE ITS LAST DATE, from KE / KV head 0 (zeroL) and from K1 head 1 (oneL).
   odd_reads   : an odd date (lin3xz1_plain.oddSlot: the gap of its own marker, then a fee train or a fee and the older word); exits lowFront, oddF1;
   spent_reads : a date 2 mod 4 whose visit is spent (lin3xz1_spent.fields: a marker and the older word); exits F1, FV;
   carry_reads : a date 0 mod 4 whose visit leaves one bare gap (lin3xz6_carry); exits FE, F1.
   The row (d,r) and the date are arguments; no level, no cap, no test. *)
From L3 Require lin3ze2_child1 lin3ze2_cell lin3xz1_plain lin3xz1_spent lin3xz6_carry lin3xs6_z_i24_link lin3xs6_z_f80_f54_fee lin3f54_fee lin3xs6_z_v23_word lin3xs6_z_v13_slot lin3e331_unit lin3e707_cost lin3x11_debris lin3f79_base lin3f27_link lin3xs6_z_f27_link lin3e715_saved lin3w36_row lin3xe2_row lin3i42_link lin3v11_tie lin3e723_intro lin3e39_sz lin3e722_place lin3f23_bottom lin3ya8_z_xu3_core lin3e288_reserve lin3e570_slots lin3e729_slots lin3e729_caller lin3e768_pass lin3e565_seed lin3e565_tail lin3e772_index lin3h97_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e105_skel lin3e111_marg lin3e123_tg lin3e525_tick lin3e573_order lin3e714_train lin3xs6_z_e714_reserve lin3xs6_z_e714_step lin3e93_sweep lin3xs6_z_f10_guard lin3xs6_z_f23_read lin3e136_foldv lin3e131_foldw.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation frontAt := lin3xs6_z_f27_link.frontAt.
Local Notation frontX := lin3ya8_z_xu3_core.frontX.
Local Notation taggedGap := lin3e715_saved.taggedGap.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation zeroL := lin3ze2_child1.zeroL.
Local Notation oneL := lin3ze2_child1.oneL.
Local Notation transL := lin3f79_base.StepOKL_trans.
Local Notation itemL := lin3f79_base.vitemVC_okL.
Local Notation priceA := lin3e722_place.priceA.
Local Notation priceB := lin3e723_intro.priceB.
Local Notation residueB := lin3e723_intro.residueB.
Local Notation ChSz := lin3e39_sz.ChSz.
(* one saved gap *)
Lemma gap_X mg P g y s : rOK mg -> 128<=P -> taggedGap P g -> 64<=y -> y+2<=limit P -> frontX 0 mg P y s -> exists e,vtrain s [g]=Some e /\ frontAt mg P FE (S y) e.
Proof.
 intros R0 L Tg Y Lim H. assert (R:(1<=mg)%Z) by (unfold rOK in R0;lia). destruct H as [H|H].
 - destruct (lin3xs6_z_f27_link.gaps_front mg P FE [g] y s R L (Forall_cons _ Tg (Forall_nil _)) Y ltac:(cbn [length];lia) H) as (e & E & M). cbn [length lin3f27_link.afterGaps lin3f27_link.gapAdj] in M.
   exists e. split;[exact E|]. replace (S y) with (y+1-0) by lia. exact M.
 - destruct (lin3xs6_z_f27_link.gaps_front mg P FV [g] (S y) s R L (Forall_cons _ Tg (Forall_nil _)) ltac:(lia) ltac:(cbn [length];lia) H) as (e & E & M). cbn [length lin3f27_link.afterGaps lin3f27_link.gapAdj] in M.
   exists e. split;[exact E|]. replace (S y) with (S y+1-1) by lia. exact M.
Qed.
Lemma gap_1 mg P g y s : rOK mg -> 128<=P -> taggedGap P g -> 64<=y -> y+2<=limit P -> margin mg (p4 P) K1 1 y 3 s -> exists e,vtrain s [g]=Some e /\ frontAt mg P F1 (S y) e.
Proof.
 intros R0 L Tg Y Lim H. assert (R:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (lin3xs6_z_f27_link.gaps_front mg P F1 [g] y s R L (Forall_cons _ Tg (Forall_nil _)) Y ltac:(cbn [length];lia) H) as (e & E & M). cbn [length lin3f27_link.afterGaps lin3f27_link.gapAdj] in M.
 exists e. split;[exact E|]. replace (S y) with (y+1-0) by lia. exact M.
Qed.
Lemma fee_two P y : 128<=P -> lin3i42_link.feeRange P y -> rN y=3 -> lin3f54_fee.feeOK2 P y.
Proof. intros L (A & B) C. split;[|exact (conj B C)]. intros q Q. pose proof (lin3e707_cost.small_cost P q L Q) as S0. lia. Qed.
(* A GAP, THEN THE CROSSED SLOT of an odd date: G = the six marker, a fee, and the older word or none *)
Definition crossOK P (y:N) (b:option N) : Prop := match b with None => lin3i42_link.feeRange P y /\ rN y=3 | Some h => lin3h97_link.pairOK P y h end.
Lemma cross_X mg P g y b n : rOK mg -> rOK (mg+1) -> 128<=P -> taggedGap P g -> crossOK P y b -> zeroL P mg (match b with None => FV | Some _ => F1 end) (fun T=>trailRuns [g] (slotRuns P (n,sixGap P,Some y,b) T)).
Proof.
 intros R0 R1 L Tg C w s Q Lim H. destruct (gap_X mg P g w s R0 L Tg ltac:(unfold Pnx in Q;lia) ltac:(lia) H) as (e & E & M). destruct b as [h|];cbn [crossOK] in C.
 - destruct (lin3xs6_z_i24_link.pair_plain mg P y h (S w) e R0 L C ltac:(lia) ltac:(lia) M) as (o & l & e2 & Run & M2 & D).
   do 2 eexists. exists e2,(S w+3*P+7). split;[exact (transL _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ E) Run)|]. split;[exact M2|]. split;[lia|]. split;[lia|].
   intro T. rewrite trailRuns_den,lin3e331_unit.markers. unfold lin3e729_slots.slotRuns. rewrite D. reflexivity.
 - destruct C as (Fr & Y3). destruct (lin3xs6_z_f80_f54_fee.bottom_fee2 mg P FE y (S w) e R0 L ltac:(discriminate) (fee_two P y L Fr Y3) ltac:(lia) ltac:(lia) M) as (o & l & e2 & Run & M2 & D).
   do 2 eexists. exists e2,(S w+P+4). split;[exact (transL _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ E) Run)|]. split;[exact M2|]. split;[lia|]. split;[lia|].
   intro T. rewrite trailRuns_den,lin3e331_unit.markers. unfold lin3e729_slots.slotRuns. cbn [runsB]. rewrite D. reflexivity.
Qed.
Lemma cross_1 mg P g y b n : rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> taggedGap P g -> crossOK P y b -> oneL P mg (match b with None => FE | Some _ => F1 end) (fun T=>trailRuns [g] (slotRuns P (n,sixGap P,Some y,b) T)).
Proof.
 intros R0 R1 L D4 Tg C w s Q Lim H. destruct (gap_1 mg P g w s R0 L Tg ltac:(unfold Pnx in Q;lia) ltac:(lia) H) as (e & E & M). destruct b as [h|];cbn [crossOK] in C.
 - destruct (lin3xs6_z_v23_word.pair_one1 mg P y h (S w) e R0 R1 L D4 C ltac:(lia) ltac:(lia) M) as (o & l & e2 & Run & M2 & D).
   do 2 eexists. exists e2,(S w+3*P+9). split;[exact (transL _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ E) Run)|]. split;[exact M2|]. split;[lia|]. split;[lia|].
   intro T. rewrite trailRuns_den,lin3e331_unit.markers. unfold lin3e729_slots.slotRuns. rewrite D. reflexivity.
 - destruct C as (Fr & Y3). destruct (lin3xs6_z_f80_f54_fee.bottom_fee2 mg P F1 y (S w) e R0 L ltac:(discriminate) (fee_two P y L Fr Y3) ltac:(lia) ltac:(lia) M) as (o & l & e2 & Run & M2 & D).
   do 2 eexists. exists e2,(S w+P+4). split;[exact (transL _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ E) Run)|]. split;[exact M2|]. split;[lia|]. split;[lia|].
   intro T. rewrite trailRuns_den,lin3e331_unit.markers. unfold lin3e729_slots.slotRuns. cbn [runsB]. rewrite D. reflexivity.
Qed.
(* one marker read from KE or KV, the carrier lifted: stays on KE *)
Lemma mark_X mg P G w s : rOK mg -> rOK (mg+1) -> 512<=P -> (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z -> Z.to_nat (mg-536870912)+(Pnx P+36)<=w -> w+4*P+13<=limit P -> frontX 0 mg P w s ->
 exists a,vitemV s (VW (WM G))=Some a /\ margin (mg+1) (p4 (Pnx P)) KE 0 (S w) (rN G) a.
Proof.
 intros R0 R1 L Gb Y Lim H. assert (M9:(0<=mg)%Z) by (unfold rOK in R0;lia). set (Q:=Pnx P) in *.
 pose proof (lin3e707_cost.small_cost P w ltac:(lia) ltac:(unfold limit in Lim;lia)) as S0. pose proof (lin3e707_cost.small_cost P (S w) ltac:(lia) ltac:(unfold limit in Lim;lia)) as S1.
 assert (Mono:(p4 P<=p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 destruct H as [H|H].
 - pose proof (lift_any mg (p4 P) Q KE 0 w 3 s R0 (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
   exact (bank_marker (mg+1) (p4 Q) KE 0 w 3 s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold Q,Pnx in Y;lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)).
 - pose proof (lift_any mg (p4 P) Q KV 0 (S w) 3 s R0 (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
   exact (lin3xs6_z_v13_slot.rejoin_any (mg+1) (p4 Q) 0 (S w) s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)).
Qed.
(* A MARKER AND THE OLDER WORD *)
Lemma word_X mg P G g n : rOK mg -> rOK (mg+1) -> 512<=P -> P mod 4=0 -> priceA P G -> priceB P g -> ChSz P -> residueB P g=3 -> zeroL P mg F1 (slotRuns P (n,G,None,Some g)).
Proof.
 intros R0 R1 L D4 ((Ga & Gb) & Gr) Pb Ch Rb w s Q Lim H. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0.
 destruct (mark_X mg P G w s R0 R1 L ltac:(lia) Q Lim H) as (a & E & M). rewrite Gr in M.
 destruct (lin3xs6_z_v23_word.word_from_E0 (mg+1) P g (S w) a R1 ltac:(lia) D4 Pb Ch Rb ltac:(unfold rOK in R0;lia) ltac:(lia) M) as (e & It & M2).
 do 2 eexists. exists e,(S w+2*P+5). split;[exact (transL _ _ _ _ _ _ _ (itemL _ _ _ E) (itemL _ _ _ It))|]. split;[exact M2|]. split;[lia|]. split;[lia|].
 intro T. unfold lin3e729_slots.slotRuns. cbn [runsA]. rewrite trailRuns_den,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
Lemma word_1 mg P G g n : rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> priceA P G -> priceB P g -> ChSz P -> residueB P g=3 -> oneL P mg FV (slotRuns P (n,G,None,Some g)).
Proof.
 intros R0 R1 L D4 Pa Pb Ch Rb w s Q Lim H.
 destruct (lin3xs6_z_v23_word.word_alone1 mg P G g w s R0 R1 L D4 Pa Pb Ch Rb Q ltac:(lia) H) as (o & l & e & Run & M & D). exists o,l,e,(w+2*P+8). split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|exact D].
Qed.
(* ---- the rows *)
Section Plain.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : lin3xz1_plain.plainDate d r x i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Theorem odd_reads mg : x mod 2=1 -> rOK mg -> rOK (mg+1) -> zeroL P mg (lin3xe2_row.lowFront x) (lin3xz1_plain.oddSlot d r x) /\ oneL P mg (lin3xz1_plain.oddF1 x) (lin3xz1_plain.oddSlot d r x).
Proof.
 intros Od R0 R1. destruct (lin3xz1_plain.facts d r x i H) as (Big & D4 & _). pose proof (lin3xz1_plain.own_gap d r x i H) as Tg. destruct (lin3xz1_plain.odd_slot d r x i H Od) as (Bg & Fb & _ & F2).
 unfold lin3xz1_plain.oddSlot. unfold lin3w36_row.crossOf in *. destruct (lin3e729_caller.returnFields d r x) as [[[n G] a] b]. set (h0:=lin3e288_reserve.hold P G y) in *.
 assert (C:crossOK P h0 b /\ lin3xe2_row.lowFront x=(match b with None => FV | Some _ => F1 end) /\ lin3xz1_plain.oddF1 x=(match b with None => FE | Some _ => F1 end)).
 { destruct b as [h|];cbn [crossOK lin3i42_link.botOKG lin3i42_link.botG lin3v11_tie.botG2 fst snd] in *.
   - destruct Bg as (_ & _ & Pr). injection Fb as E1. injection F2 as E2. split;[exact Pr|]. split;symmetry;assumption.
   - destruct Bg as (_ & _ & _ & Fr). injection Fb as E1 E3. injection F2 as E2. split;[split;[exact Fr|exact E3]|]. split;symmetry;assumption. }
 destruct C as (C & -> & ->). split;[exact (cross_X mg P _ _ b _ R0 R1 ltac:(lia) Tg C)|exact (cross_1 mg P _ _ b _ R0 R1 ltac:(lia) D4 Tg C)].
Qed.
Theorem spent_reads mg : x mod 4=2 -> rOK mg -> rOK (mg+1) -> zeroL P mg F1 (slotRuns P (lin3xz1_spent.fields d r x)) /\ oneL P mg FV (slotRuns P (lin3xz1_spent.fields d r x)).
Proof.
 intros M4 R0 R1. destruct (lin3xz1_plain.facts d r x i H) as (Big & _). pose proof (lin3xz1_spent.spent_slot d r x i H M4) as B. destruct (lin3xz1_spent.spent_shape d r x i H M4) as (n & G & g & E). rewrite E in *.
 cbn [lin3i42_link.botOKG] in B. destruct B as (_ & D4 & Pa & Pb & Ch & Rb). split;[exact (word_X mg P G g n R0 R1 ltac:(lia) D4 Pa Pb Ch Rb)|exact (word_1 mg P G g n R0 R1 ltac:(lia) D4 Pa Pb Ch Rb)].
Qed.
Local Notation gap := (lin3e768_pass.backGap P y (lin3e570_slots.feeAt d r (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)))).
Theorem carry_reads mg : x mod 4=0 -> (15*lin3e772_index.chargeAt P y<=352*4^Z.of_nat P)%Z -> rOK mg -> rOK (mg+1) -> zeroL P mg FE (trailRuns [gap]) /\ oneL P mg F1 (trailRuns [gap]).
Proof.
 intros M4 Ch R0 R1. destruct (lin3xz1_plain.facts d r x i H) as (Big & _). destruct (lin3xz6_carry.gap_size d r x i H M4 Ch) as (_ & Gb & Gr). split;intros w s Q Lim A.
 - destruct (mark_X mg P gap w s R0 R1 ltac:(lia) Gb Q Lim A) as (e & E & M). rewrite Gr in M. do 2 eexists. exists e,(S w). split;[exact (itemL _ _ _ E)|]. split;[exact M|]. split;[lia|]. split;[lia|]. intro T. reflexivity.
 - destruct (lin3ze2_cell.gap_read1 mg P gap w s R0 R1 ltac:(lia) Gr Gb Q Lim A) as (o & l & e & S1 & S2 & S3). exists o,l,e,(w+1). split;[exact S1|]. split;[exact S2|]. split;[lia|]. split;[lia|exact S3].
Qed.
End Plain.

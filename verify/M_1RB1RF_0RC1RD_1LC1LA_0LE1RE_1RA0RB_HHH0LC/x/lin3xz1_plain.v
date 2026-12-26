(* lin3xz1_plain (stage lin3xz1; by hand in work/lin3xz1/gen4.py): THE UNPAID ROW BELOW AP WHOSE DATE IS ONE BEFORE ITS LAST DATE: an ODD date (quiet: gap and crossed slot), and a date 2 mod 4 whose visit is spent (paidFields).  The row (d,r), the date x, the index i are arguments.
   odd_visit, odd_walk, odd_raised   : slot = the gap of the date's own marker, then crossOf; exits lowFront (from FE / KV), oddF1 (from F1).
   spent_visit1, spent_walk, spent_raised : slot = paidFields; exits F1 (from FE / KV), FV (from F1).  No level cap, no width, no test. *)
From L3 Require lin3e715_saved lin3e715_saved lin3e657_gap lin3xz1_walk lin3v18_slot lin3v18_second lin3w36_row lin3xe2_row lin3xu8_visit lin3e647_price lin3e766_view lin3e766_turn lin3f34_rows lin3e570_row.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e111_marg lin3e554_source lin3e653_start lin3e671_law lin3v13_scan lin3xs6_z_v13_scan.
From L3 Require lin3e20_zone lin3e573_order lin3e716_iter lin3e725_tag lin3e766_roll lin3f27_link lin3h97_row lin3i42_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3xs6_z_i03_scan lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tie lin3xs6_z_v11_tie lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3x92_scan lin3xs6_z_x92_scan.
From L3 Require lin3e331_unit.
From L3 Require lin3h24_two lin3e111_int lin3e767_fund lin3e768_prior lin3w01_ties lin3exi_bottom lin3e40_w4 lin3e38_sz lin3e9_unit lin3xv4_visit lin3xv4_read lin3ya8_z_xv4_read lin3ya8_z_xt2_read lin3xt2_even lin3e695_drop lin3e570_row lin3e729_caller lin3e722_price lin3e565_seed lin3e565_tail lin3e766_growth lin3e663_drift lin3e664_head lin3e675_zero lin3e716_rear lin3e108_end lin3xe5_cut lin3x11_guard lin3h78_wide lin3w11_rows lin3w12_rowg lin3f56_lean lin3i49_form lin3i41_prices lin3e735_fee lin3f27_link.
From L3 Require Import lin3xv4_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Local Notation taggedGap := lin3e715_saved.taggedGap.
Local Notation gapAt := lin3e657_gap.gapAt.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation slotE := lin3xz1_walk.slotE.
Local Notation slotF1 := lin3xz1_walk.slotF1.
Local Notation crossOf := lin3w36_row.crossOf.
Local Notation lowFront := lin3xe2_row.lowFront.
(* one more saved gap before a slot *)
Lemma gap_E P mg g v f : 128<=P -> rOK mg -> rOK (mg+1) -> taggedGap P g -> botOKG P (FE,3) v -> botG (FE,3) v=(f,3) -> slotE P mg f (fun T=>trailRuns [g] (slotRuns P v T)).
Proof.
 intros L R0 R1 Tg Bg Fb y s Lo Hi A.
 assert (M:exists e y1,vtrain s [g]=Some e /\ stateG mg P (FE,3) y1 e /\ y<=y1<=S y).
 { destruct A as [A|A].
   - destruct (gaps_G mg P (FE,3) [g] y s R0 L (Forall_cons _ Tg (Forall_nil _)) ltac:(unfold Pnx in Lo;lia) ltac:(cbn [length];lia) Logic.I A) as (e & E1 & M1). cbn [length gapsG gapAdjG fst snd] in M1. do 2 eexists. split;[exact E1|]. split;[exact M1|lia].
   - destruct (gaps_G mg P (FV,3) [g] (S y) s R0 L (Forall_cons _ Tg (Forall_nil _)) ltac:(unfold Pnx in Lo;lia) ltac:(cbn [length];lia) (or_introl eq_refl) A) as (e & E1 & M1). cbn [length gapsG gapAdjG fst snd Nat.eqb] in M1. do 2 eexists. split;[exact E1|]. split;[exact M1|lia]. }
 destruct M as (e & y1 & E1 & M1 & Y1).
 destruct (lin3xs6_z_i44_link.bottom_linkG mg P (FE,3) v y1 e R0 R1 L Bg ltac:(lia) ltac:(lia) M1) as (o & l & e2 & y2 & B1 & B2 & B3 & B4 & B5). rewrite Fb in B2.
 do 3 eexists. exists y2. split;[exact (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ E1) B1)|]. split;[exact B2|]. split;[lia|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,B5. reflexivity.
Qed.
Lemma gap_F1 P mg g v f : 128<=P -> rOK mg -> rOK (mg+1) -> taggedGap P g -> botOKG2 P (F1,3) v -> botG2 (F1,3) v=(f,3) -> slotF1 P mg f (fun T=>trailRuns [g] (slotRuns P v T)).
Proof.
 intros L R0 R1 Tg Bg Fb y s Lo Hi A.
 destruct (gaps_G mg P (F1,3) [g] y s R0 L (Forall_cons _ Tg (Forall_nil _)) ltac:(unfold Pnx in Lo;lia) ltac:(cbn [length];lia) Logic.I A) as (e & E1 & M1). cbn [length gapsG gapAdjG fst snd] in M1.
 destruct (lin3xs6_z_v11_tie.bottom_linkG2 mg P (F1,3) v (y+1-0) e R0 R1 L Bg ltac:(lia) ltac:(lia) M1) as (o & l & e2 & y2 & B1 & B2 & B3 & B4 & B5). rewrite Fb in B2.
 do 3 eexists. exists y2. split;[exact (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ E1) B1)|]. split;[exact B2|]. split;[lia|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,B5. reflexivity.
Qed.
Definition plainDate d r (x i:nat) : Prop := let y:=rowPrice d r x in
 lin3e42_fast.RegA (dP d) /\ lin3e725_tag.plainRow d r /\ lin3e729_row.readyRow d r i x (S x) /\ 12<=x /\ (y<=AP (dP d))%Z /\ (y<tollL (dP d))%Z /\
 (forall a,1<=a<x -> lin3e722_price.earlyPrice (dP d) (rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Definition oddF1 (x:nat) : lin3f27_link.front := if x mod 4 =? 1 then FE else F1.
Section Plain.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : plainDate d r x i.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r x).
Lemma facts : 976<=P /\ P mod 4=0 /\ (2<=dlam d)%Z /\ lin3e664_prefix.viable d r /\ lin3e318_three.rapid d /\ lin3e695_drop.linedUp d /\ x/2<=x /\ (0<=y)%Z.
Proof.
 pose proof H as (R & Pl & Rd & X12 & _). destruct (Rd ltac:(lia)) as (V & L & Rp & _ & Li & _). assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
 split;[exact (proj1 (proj1 R))|]. split;[exact (proj1 (proj2 Pl))|]. split;[rewrite L;apply lin3e40_w4.lamT_ge|]. split;[exact V|]. split;[exact Rp|]. split;[exact Li|]. split;[exact Hx|].
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r x (x/2) V Hx)).
Qed.
Lemma marks_low a : a<=x/2 -> (valueAt d r x a<=AP P)%Z.
Proof.
 intro A. destruct facts as (_ & _ & _ & V & _ & _ & Hx & _). pose proof H as (_ & _ & _ & X12 & Cap & _).
 refine (Z.le_trans _ _ _ _ Cap). change y with (valueAt d r x (x/2)).
 exact (lin3e573_order.mark_order d r x a x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) Hx (le_n _) ltac:(lia)).
Qed.
Lemma tags_half : lin3e725_tag.pricesFit d r (S x) (x/2).
Proof. destruct facts as (_ & _ & _ & _ & _ & _ & Hx & _). exact (lin3e725_tag.tags_before d r x (x/2) (proj1 (proj2 H)) Hx (fun a A=>marks_low a (Nat.lt_le_incl _ _ A))). Qed.
Lemma own_gap : taggedGap P (gapAt d r (S x) (x/2)).
Proof.
 destruct facts as (Big & D4 & _ & V & _ & _ & Hx & Y0). pose proof H as (R & Pl & _ & X12 & Cap & _).
 unfold gapAt. replace (S x-1) with x by lia. apply lin3e715_saved.tagged_price;[exact (proj1 R)|exact D4| |exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))].
 exact (conj Y0 Cap).
Qed.
Section Walks.
(* any slot read on both sides *)
Variables (S0:list run->list run) (f f1:lin3f27_link.front).
Hypothesis RE : forall mg,rOK mg -> rOK (mg+1) -> slotE P mg f S0.
Hypothesis R1' : forall mg,rOK mg -> rOK (mg+1) -> slotF1 P mg f1 S0.
Theorem edge_walk mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S x)+4<=limit P ->
 walkB mg P (fr,3) (lin3xz1_walk.edgeF f f1 fr,3) lo hi (rowGrow d r x (S x)) 1 (fun T=>afterPasses d r (S x) (x/2) (S x) (S0 T)).
Proof.
 intros A0 A1 Lo Hi. destruct facts as (Big & _). pose proof H as (_ & _ & _ & X12 & _).
 exact (lin3xz1_walk.zero_walk d r x Big ltac:(lia) tags_half S0 f f1 mg fr lo hi (RE mg A0 A1) (R1' mg A0 A1) A0 Lo Hi).
Qed.
Theorem edge_raised mg fr lo hi : lin3exv_edge.spentMark d r (S x) -> lin3e716_turn.digitOK d r (S x) -> fr<>FV -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S (S x))+4<=limit P ->
 walkB mg P (fr,3) (f,3) lo hi (rowGrow d r x (S (S x))) 1 (fun T=>afterPasses d r (S x) (x/2) (S (S x)) (S0 T)).
Proof.
 intros Sp Dg Nf A0 A1 Lo Hi. destruct facts as (Big & _ & _ & _ & Rp & Li & _). pose proof H as (_ & Pl & _ & X12 & _ & _ & _ & Cl).
 exact (lin3xz1_walk.raised_walk d r x Big ltac:(lia) tags_half Pl Rp Li Cl Dg S0 f mg fr lo hi (RE mg A0 A1) Sp Nf A0 Lo Hi).
Qed.
End Walks.
(* ---- an odd date *)
Definition oddSlot (T:list run) : list run := trailRuns [gapAt d r (S x) (x/2)] (slotRuns P (crossOf d r x) T).
Section Odd.
Hypothesis Od : x mod 2=1.
Lemma odd_slot : botOKG P (FE,3) (crossOf d r x) /\ botG (FE,3) (crossOf d r x)=(lowFront x,3) /\ botOKG2 P (F1,3) (crossOf d r x) /\ botG2 (F1,3) (crossOf d r x)=(oddF1 x,3).
Proof.
 destruct facts as (Big & D4 & L2 & _ & _ & _ & _ & Y0). pose proof H as (R & Pl & _ & X12 & Cap & _ & Pay & _).
 unfold crossOf,lowFront,oddF1. destruct (lin3v18_slot.odd_phase x ltac:(lia) Od) as (j & [E|E]).
 - pose proof (lin3v18_slot.cross_none d r j R D4 L2 y ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as C. rewrite <-E in C.
   replace (x mod 4) with 1. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j) with (1+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   assert (Ef:exists n G,lin3e729_caller.returnFields d r x=(n,G,None,None)).
   { pose proof (lin3i49_form.ret_cut d r j 0 ltac:(lia)) as F. rewrite Nat.add_0_r,<-E,lin3i41_prices.fields_none in F. rewrite F. do 2 eexists. reflexivity. }
   destruct Ef as (n & G & Ef). rewrite Ef in C|-*. cbn [Nat.eqb].
   destruct C as (A & B). cbn [botOKG botG botOKG2 botG2 fst snd] in *. injection B as Rn. destruct A as (_ & _ & A3 & A4).
   split;[split;[reflexivity|split;[discriminate|exact (conj A3 A4)]]|]. split;[rewrite Rn;reflexivity|]. split;[split;[reflexivity|split;[discriminate|exact (conj A3 A4)]]|rewrite Rn;reflexivity].
 - pose proof (lin3v18_slot.cross_word d r j R D4 L2 y ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as C. rewrite <-E in C.
   replace (x mod 4) with 3. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j+2) with (3+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   assert (Ef:exists n G g,lin3e729_caller.returnFields d r x=(n,G,None,Some g)).
   { pose proof (lin3i49_form.ret_cut d r j 2 ltac:(lia)) as F. rewrite <-E,(lin3i41_prices.fields_word d r j L2) in F. rewrite F. do 3 eexists. reflexivity. }
   destruct Ef as (n & G & g & Ef). rewrite Ef in C|-*. cbn [Nat.eqb].
   destruct C as (A & B). cbn [botOKG botG botOKG2 botG2 fst snd] in *. destruct A as (_ & A3 & A4).
   split;[exact (conj eq_refl (conj A3 A4))|]. split;[reflexivity|]. split;[split;[right;exact (conj eq_refl D4)|exact (conj A3 A4)]|reflexivity].
Qed.
Lemma odd_E mg : rOK mg -> rOK (mg+1) -> slotE P mg (lowFront x) oddSlot.
Proof. intros A0 A1. destruct facts as (Big & _). destruct odd_slot as (A & B & _). exact (gap_E P mg _ _ _ ltac:(lia) A0 A1 own_gap A B). Qed.
Lemma odd_F1 mg : rOK mg -> rOK (mg+1) -> slotF1 P mg (oddF1 x) oddSlot.
Proof. intros A0 A1. destruct facts as (Big & _). destruct odd_slot as (_ & _ & A & B). exact (gap_F1 P mg _ _ _ ltac:(lia) A0 A1 own_gap A B). Qed.
Theorem odd_visit A R z c : lin3e647_price.priceStop d r (S x) x -> lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c -[tm]->* dst /\ A (afterPasses d r (S x) (x/2) (S x) (oddSlot R)) (S x) [] dst.
Proof.
 intros St Fl Wk Sa Rt. pose proof H as (_ & _ & Rdy & X12 & Cap & Tl & _).
 destruct (lin3e766_view.retry_row A d r i x (S x) R z c [] Fl Wk ltac:(lia) St Rdy (fun _=>or_introl Od) Sa Rt) as (dst & Run & Out). exists dst. split;[exact Run|].
 unfold lin3e766_view.retryRow,lin3e766_roll.returnedRuns in Out. rewrite (proj2 (Nat.ltb_lt x (S x)) (Nat.lt_succ_diag_r x)),(proj2 (Z.ltb_lt _ _) Tl) in Out. cbn [andb runsZ] in Out.
 unfold oddSlot,crossOf. destruct (lin3e729_caller.returnFields d r x) as [[[n G] a] b]. rewrite (lin3w36_row.cross_shape d r x b R Cap n G) in Out. exact Out.
Qed.
Theorem odd_walk mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S x)+4<=limit P ->
 walkB mg P (fr,3) (lin3xz1_walk.edgeF (lowFront x) (oddF1 x) fr,3) lo hi (rowGrow d r x (S x)) 1 (fun T=>afterPasses d r (S x) (x/2) (S x) (oddSlot T)).
Proof. exact (edge_walk oddSlot _ _ odd_E odd_F1 mg fr lo hi). Qed.
Theorem odd_raised mg fr lo hi : lin3exv_edge.spentMark d r (S x) -> lin3e716_turn.digitOK d r (S x) -> fr<>FV -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S (S x))+4<=limit P ->
 walkB mg P (fr,3) (lowFront x,3) lo hi (rowGrow d r x (S (S x))) 1 (fun T=>afterPasses d r (S x) (x/2) (S (S x)) (oddSlot T)).
Proof. exact (edge_raised oddSlot _ odd_E mg fr lo hi). Qed.
End Odd.
End Plain.

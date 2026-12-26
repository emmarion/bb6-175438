(* lin3xz1_miss (stage lin3xz1; written by work/lin3xz1/gen3.py, the facts from lin3ya8_z_xv4_link's Section Lean): THE MISSED (LEANING) ROW WHOSE DATE IS ONE BEFORE ITS LAST DATE.  The row (d,r), the date x and the index i are arguments.
   missDate    : lin3xv4_link.leanDate at the last date S x: no S x < m, no marker 0 before the last date.
   miss_read, miss_read1 : its slot is read from FE / KV (exit leanFront) and from F1 (exit missF1).
   miss_visit  : the visit, up to the last date S x, in any clock;   miss_walk : no layer;   miss_raised : last date S (S x), marker 0 of S x gone.  No level cap, no width, no test. *)
From L3 Require lin3xz1_read1 lin3xz1_walk.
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
Definition missDate d r (x i:nat) : Prop := let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat (dP d))%Z in
 lin3e42_fast.RegA (dP d) /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ x<S x /\ 12<=x /\
 (dM d<y)%Z /\ (AP (dP d)<y)%Z /\ (100*y<=1066*X)%Z /\ (x mod 2=0 -> (867*X<=100*y)%Z) /\
 (forall a,1<=a<x -> lin3e722_price.earlyPrice (dP d) (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Definition missF1 (x:nat) : lin3f27_link.front := match x mod 4 with 1 => lin3f27_link.FE | 2 => lin3f27_link.FV | _ => lin3f27_link.F1 end.
Section Miss.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : missDate d r x i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slot := (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r x)).
Lemma half_le : x/2<=x. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma forms : (AP P=8*4^Z.of_nat P-3*Z.of_nat P-12 /\ 3*tollL P=32*4^Z.of_nat P-9*Z.of_nat P-20 /\ 65536*(Z.of_nat P+2)<4^Z.of_nat P)%Z.
Proof.
 pose proof (proj1 (proj1 H)) as R.
 split;[exact (lin3h78_wide.ap_form _ R)|]. split;[exact (lin3h78_wide.toll_form _ R)|exact (lin3w11_rows.size_pow _ (proj1 R))].
Qed.
Lemma band : (AP P<y<tollL P)%Z.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & B & _). destruct forms as (_ & T & S0). lia. Qed.
Lemma even_over : x mod 2=0 -> 976<=P /\ (lin3xe3_num.overrun P y<=0)%Z.
Proof.
 intro E. pose proof (proj1 (proj1 H)) as R. split;[exact (proj1 R)|]. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A & _). specialize (A E). destruct forms as (_ & T & S0).
 unfold lin3xe3_num.overrun. destruct (lin3exi_bottom.size_facts P (proj1 R)) as (w & _ & _ & _ & _ & _ & Sx). rewrite Sx,p4_eq. lia.
Qed.
Lemma low_band : (3*tollL P-3*y<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Proof. pose proof band as B. pose proof (proj1 (proj1 (proj1 H))) as Bg. destruct forms as (A & T & S0). lia. Qed.
Lemma drop_nums : let K:=lin3e716_rear.fall d y in 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-y))%Z.
Proof.
 destruct H as (_ & _ & _ & Rd & Jm & _). destruct (Rd ltac:(lia)) as (_ & _ & _ & _ & Li & Mk).
 destruct (proj2 (lin3e695_drop.aligned_drop d y Li (Mk x (x/2) (le_n _) (le_n _)) band)) as (B1 & B2 & _). exact (conj B1 B2).
Qed.
Lemma marks j : j<x/2 -> (valueAt d r x j<=AP P)%Z.
Proof.
 intro Hj. destruct H as (_ & Pl & Kp & Rd & Jm & X12 & _ & A & B & _). destruct (Rd ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _). destruct forms as (Fa & _ & S0).
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia). pose proof half_le as Hx.
 assert (X0:(0<4^Z.of_nat P)%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (T:(3*valueAt d r x (x/2-1)<=valueAt d r x (S (x/2-1)))%Z).
 { apply lin3x11_guard.third_marker;[exact D|exact Kp|rewrite L;pose proof (lin3e766_growth.fifty i) as F;lia|lia|].
   replace (S (x/2-1)) with (x/2) by lia. change (0<=y)%Z. lia. }
 replace (S (x/2-1)) with (x/2) in T by lia. change (valueAt d r x (x/2)) with y in T.
 pose proof (lin3e573_order.mark_order d r x j x (x/2-1) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) as O. lia.
Qed.
Lemma phase : exists j s,s<=3 /\ x=lin3e565_seed.thirdDate j+s /\ x mod 4=(1+s) mod 4.
Proof.
 destruct H as (_ & _ & _ & _ & _ & X12 & _). exists (lin3e565_tail.thirdLength x),(x-lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)).
 destruct (lin3e565_tail.third_tail x ltac:(lia)) as (T1 & T2). split;[lia|]. split;[lia|].
 set (j:=lin3e565_tail.thirdLength x) in *. unfold lin3e565_seed.thirdDate in *. set (s:=x-(9+4*j)) in *.
 replace x with (1+s+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity.
Qed.
Theorem slot_ok : let '(_,G,a,b):=lin3e729_caller.returnFields d r x in
 (p4 (P-10)<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z /\ lin3ya8_z_xv4_read.slotRead P G a b /\ lin3xv4_read.frontL b=leanFront x /\ lin3xz1_read1.front1 a b=missF1 x.
Proof.
 pose proof H as (R & Pl & _ & Rd & Jm & X12 & _ & _ & Hi & Ev & Early & _). destruct (Rd ltac:(lia)) as (_ & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 (proj2 Pl)) as D4. pose proof (proj1 R) as Rs. pose proof (proj1 Rs) as Big.
 destruct phase as (j & s & S3 & Es & Em). destruct (lin3w12_rowg.slot_any d r j s x R D4 L2 S3 Es Early) as (Bg & Fb).
 destruct forms as (Fa & Ft & S0). pose proof band as (By & By').
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & _ & _ & Sx).
 assert (Mo:(256*p4 P<=p4 (Pnx P))%Z).
 { rewrite !p4_eq. change 256%Z with (4^4)%Z. rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;unfold Pnx;lia. }
 pose proof (p4_eq P) as E4. rewrite <-Ew. rewrite <-E4 in *.
 destruct s as [|[|[|[|s]]]];[| | | |exfalso;lia].
 - rewrite Nat.add_0_r in Es. pose proof (lin3i49_form.ret_cut d r j 0 ltac:(lia)) as E. rewrite Nat.add_0_r,<-Es,lin3i41_prices.fields_none in E. rewrite E in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as ((A1 & A2) & _). destruct A1 as (A3 & A4).
   split;[lia|]. split;[exact A2|]. unfold leanFront,missF1. rewrite Em. split;reflexivity.
 - assert (E1:x=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x))).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 1) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   rewrite (lin3e767_fund.phase_one d r x E1) in Bg,Fb|-*.
   assert (E2:x mod 2=0) by (rewrite Es;unfold lin3e565_seed.thirdDate;replace (9+4*j+1) with ((5+2*j)*2) by lia;apply Nat.Div0.mod_mul). specialize (Ev E2).
   cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in Bg,Fb. destruct Bg as (_ & _ & _ & A3). injection Fb as Rn.
   split;[lia|]. split;[|unfold leanFront,missF1;rewrite Em;split;reflexivity]. split;[exact (lin3e111_int.six_res P)|]. split;[exact A3|exact Rn].
 - pose proof (lin3i49_form.ret_cut d r j 2 ltac:(lia)) as E. rewrite <-Es,(lin3i41_prices.fields_word d r j L2) in E.
   assert (Eb:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (lin3e565_seed.thirdDate j)))) by (apply Early;unfold lin3e565_seed.thirdDate in *;lia).
   pose proof (lin3xt2_even.middle_big P _ R Eb) as Mb. pose proof (lin3e735_fee.middle_price P _ R D4 Eb) as (Mc & _).
   rewrite E in Bg,Fb|-*. cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & (A3 & A4) & A5 & A6 & A7).
   pose proof (lin3e38_sz.KR_R _ Rs) as K1. pose proof (lin3e38_sz.UK_R _ Rs) as U1. pose proof (lin3e38_sz.L_A _ Rs) as L1.
   rewrite <-E4 in L1. split;[change (lin3h24_two.ownOf P) with (lin3e735_fee.middleFee P);lia|].
   split;[exact (conj A4 (conj A5 (conj A6 A7)))|unfold leanFront,missF1;rewrite Em;split;reflexivity].
 - assert (E1:x=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)+3).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 3) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   rewrite (lin3e768_prior.phase_three d r x E1) in Bg,Fb|-*.
   assert (E2:x mod 2=0) by (rewrite Es;unfold lin3e565_seed.thirdDate;replace (9+4*j+3) with ((6+2*j)*2) by lia;apply Nat.Div0.mod_mul). specialize (Ev E2).
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & ((A3 & A4) & A5 & A6 & A7)).
   split;[lia|]. split;[|unfold leanFront,missF1;rewrite Em;split;reflexivity]. split;[exact (lin3e111_int.six_res P)|]. split;[lia|exact (conj A4 (conj A5 (conj A6 A7)))].
Qed.
Theorem miss_read mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg (leanFront x) slot.
Proof.
 intros R0 R1. pose proof (proj1 (proj1 (proj1 H))) as Big. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & Hb & _). pose proof slot_ok as Sl. destruct drop_nums as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rs & Ff & _).
 exists (lin3ya8_z_xv4_read.growL P sa sb). split;[unfold lin3ya8_z_xv4_read.growL;destruct sa,sb;lia|]. split;[unfold lin3ya8_z_xv4_read.growL;destruct sa,sb;lia|]. intros q s Q Lm Ar.
 destruct (lin3ya8_z_xv4_read.read_lean P _ y G Big low_band Hb N3 N4 Gg mg sa sb q s R0 R1 Rs Q ltac:(lia) Ar) as (o & l & e & Run & M & D).
 exists o,l,e. rewrite <-Ff. exact (conj Run (conj M D)).
Qed.
Theorem miss_read1 mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg (missF1 x) slot.
Proof.
 intros R0 R1. pose proof (proj1 (proj1 (proj1 H))) as Big. pose proof H as (_ & (_ & D4 & _) & _ & _ & _ & _ & _ & _ & Hb & _). pose proof slot_ok as Sl. destruct drop_nums as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rs & _ & Ff).
 intros q s Q Lm Ar.
 destruct (lin3xz1_read1.read_lean1 P _ y G Big low_band Hb N3 N4 Gg mg sa sb q s D4 R0 R1 Rs Q Lm Ar) as (o & l & e & Run & M & D).
 exists o,l,e,(q+lin3xz1_read1.grow1 P sa sb). rewrite <-Ff. split;[exact Run|]. split;[exact M|]. assert (q<=q+lin3xz1_read1.grow1 P sa sb<=q+4*P+13) by (unfold lin3xz1_read1.grow1;destruct sa,sb;lia). split;[lia|]. split;[lia|exact D].
Qed.
Lemma miss_tags : lin3e725_tag.pricesFit d r (S x) (x/2).
Proof. exact (lin3e725_tag.tags_before d r x (x/2) (proj1 (proj2 H)) half_le marks). Qed.
Theorem miss_visit A R z c : lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c -[tm]->* dst /\ A (lin3xv4_visit.leanRow d r x (S x) R) (S x) [] dst.
Proof.
 intros Fl Wk St Rt. pose proof H as (_ & _ & _ & Rdy & _ & X12 & Q & _).
 exact (lin3xv4_visit.lean_visit A d r i x (S x) R z c Fl Wk ltac:(lia) Rdy Q band even_over ltac:(lia) St Rt).
Qed.
Theorem miss_walk mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S x)+4<=limit P ->
 walkB mg P (fr,3) (lin3xz1_walk.edgeF (leanFront x) (missF1 x) fr,3) lo hi (rowGrow d r x (S x)) 1 (lin3xv4_visit.leanRow d r x (S x)).
Proof.
 intros R0 R1 Lo Hi. pose proof H as ((( Big & _) & _) & _ & _ & _ & _ & X12 & _).
 exact (lin3xz1_walk.zero_walk d r x Big ltac:(lia) miss_tags slot _ _ mg fr lo hi (lin3xz1_walk.slotE_of _ _ _ _ (miss_read mg R0 R1)) (miss_read1 mg R0 R1) R0 Lo Hi).
Qed.
Theorem miss_raised mg fr lo hi : lin3exv_edge.spentMark d r (S x) -> lin3e716_turn.digitOK d r (S x) -> fr<>lin3f27_link.FV -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S (S x))+4<=limit P ->
 walkB mg P (fr,3) (leanFront x,3) lo hi (rowGrow d r x (S (S x))) 1 (lin3xv4_visit.leanRow d r x (S (S x))).
Proof.
 intros Sp Dg Nf R0 R1 Lo Hi. pose proof H as (((Big & _) & _) & Pl & _ & Rd & _ & X12 & _ & _ & _ & _ & _ & Cl). destruct (Rd ltac:(lia)) as (_ & _ & Rp & _ & Li & _).
 exact (lin3xz1_walk.raised_walk d r x Big ltac:(lia) miss_tags Pl Rp Li Cl Dg slot _ mg fr lo hi (lin3xz1_walk.slotE_of _ _ _ _ (miss_read mg R0 R1)) Sp Nf R0 Lo Hi).
Qed.
End Miss.

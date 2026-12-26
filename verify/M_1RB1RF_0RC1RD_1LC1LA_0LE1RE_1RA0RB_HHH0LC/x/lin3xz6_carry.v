(* lin3xz6_carry (stage lin3xz6): THE CARRYING ROW ONE BEFORE ITS LAST DATE.  Any row (d,r), date x = 0 mod 4, last date S x, price with 15 A <= 352 X; premises lin3xz1_plain.plainDate and the three gates of the visit.
     carry_visit1 : the visit: the row above takes its extra visit (R -> U), the slot is the bare gap;
     carry_walk   : no layer: exit FE from FE / KV, F1 from F1 (lin3xz1_walk.edgeF);   carry_raised : last date S (S x), marker 0 gone, exit FE.
     Marker 0 saved: lin3xy4_walk.saved_gen with carry_slot.
   No bound on the date but 12 <= x; no level, no route, no ledger, no test. *)
From L3 Require lin3xz6_read lin3xy4_read lin3xv7_slot lin3e768_pass lin3e257_div lin3e769_ready lin3e230_cost lin3e525_tick lin3e672_lean lin3xi2_spent lin3e772_index lin3e271_full lin3xz1_walk lin3xz1_plain lin3xu8_visit lin3e774_inside.
From L3 Require lin3e111_marg lin3e137_cnt lin3e227_upper lin3e257_budget lin3e27_geo lin3e554_source lin3e671_law lin3e699_guard lin3e699_pin lin3e712_rest lin3e786_fields lin3f01_enter lin3f01_trail.
From L3 Require lin3ya2_lean lin3v11_tie lin3e729_caller lin3e729_row lin3xu0_row lin3ya8_z_xt0_tall lin3w12_rowg lin3xs6_z_w12_rowg lin3xs6_z_w03_size lin3xs6_z_xi2_link lin3xi2_gone lin3xi2_spent lin3xd7_spent lin3exv_edge lin3xf5_mark lin3x92_cap lin3x92_scan lin3e716_turn lin3i12_fee lin3x93_wide lin3e669_align lin3i12_keep lin3e768_pass.
From L3 Require lin3e40_w4 lin3e573_order lin3e665_align lin3e669_align lin3e695_edge lin3e695_turn lin3e716_iter lin3e722_place lin3e722_price lin3e725_tag lin3e767_walk lin3e93_sweep lin3xs6_z_f10_guard lin3f34_rows lin3f56_lean lin3f58_keep lin3h97_row lin3h97_scan lin3i42_link lin3i49_form lin3xs6_z_i49_form lin3xs6_z_w12_guards lin3x04_gap lin3x04_spent.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e573_order lin3e659_bound lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e669_align lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e669_align lin3e93_sweep.
From L3 Require Import lin3e27_merge lin3e42_fast lin3e722_cap lin3e722_price lin3e723_intro lin3e724_tok lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e41_fin lin3e42_fast lin3e653_start lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e570_slots lin3e570_block lin3e725_tag lin3e722_price lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e20_zone lin3e27_merge lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e716_iter lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e725_tag lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e725_tag lin3e570_block lin3e767_fund lin3e722_price.
From L3 Require Import lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge lin3e724_tok lin3e565_pass lin3e34_tr lin3f27_link lin3xs6_z_f27_link lin3e767_fund.
From L3 Require Import lin3xu0_walk.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
From L3 Require Import lin3r_rules.
Local Notation limit := lin3e714_train.limit.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Local Notation slotE := lin3xz1_walk.slotE.
Local Notation slotF1 := lin3xz1_walk.slotF1.
Section Carry.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : lin3xz1_plain.plainDate d r x i.
Hypothesis M4 : x mod 4=0.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r x).
Local Notation t := (thirdDate (thirdLength x)).
Local Notation g := (feeAt d r t).
Local Notation gf := (savedAt d r t (rowGap d r (thirdLength x))).
Local Notation gap := (lin3e768_pass.backGap P y g).
Hypothesis Ch : (15*lin3e772_index.chargeAt P y<=352*4^Z.of_nat P)%Z.
Lemma phase0 : x=t+3.
Proof. pose proof H as (_ & _ & _ & X12 & _). exact (lin3xi2_spent.date40 _ M4 X12). Qed.
Lemma even0 : x mod 2=0.
Proof. pose proof (Nat.div_mod_eq x 4). replace x with (2*(x/4)*2) by lia. apply Nat.Div0.mod_mul. Qed.
Lemma gap_size : (Z.of_N gap=lin3e257_div.token P y g-2)%Z /\ (p4 P<=Z.of_N gap<=64*p4 (Pnx P))%Z /\ lin3e105_skel.rN gap=3.
Proof.
 pose proof H as (Rg & Pl & _ & X12 & _ & _ & Early & _). destruct (lin3xz1_plain.facts d r x i H) as (Big & D4 & _ & _ & _ & _ & Hx & Y0). pose proof phase0 as Ph.
 assert (Ym:(y mod 4=3)%Z) by exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
 pose proof (lin3xv7_slot.edge_token P _ _ y Rg D4 (Early (S t) ltac:(lia)) (Early (S (S t)) ltac:(lia)) Y0 Ym Ch) as Tk. cbv zeta in Tk. destruct Tk as (Gb & Gm).
 change (p4 P<=lin3e257_div.token P y g-2<=64*p4 (Pnx P))%Z in Gb. change ((lin3e257_div.token P y g-2) mod 4=3)%Z in Gm.
 pose proof (lin3f27_link.p4_nonneg P) as Q0. assert (Gz:Z.of_N gap=(lin3e257_div.token P y g-2)%Z) by (unfold lin3e768_pass.backGap;lia).
 split;[exact Gz|]. split;[rewrite Gz;exact Gb|]. unfold lin3e105_skel.rN. rewrite <-Gz in Gm. change 4%Z with (Z.of_N 4) in Gm. rewrite <-N2Z.inj_mod in Gm. lia.
Qed.
Lemma carry_slot mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg FE (trailRuns [gap]).
Proof.
 intros R0 R1. destruct (lin3xz1_plain.facts d r x i H) as (Big & _). destruct gap_size as (_ & Gb & Gr). exists 1. split;[lia|]. split;[lia|]. intros q s Q Lim A.
 exact (lin3xy4_read.gap_read mg P gap q s R0 R1 ltac:(lia) Gr Gb Q Lim A).
Qed.
Lemma carry_E mg : rOK mg -> rOK (mg+1) -> slotE P mg FE (trailRuns [gap]).
Proof. intros R0 R1. exact (lin3xz1_walk.slotE_of _ _ _ _ (carry_slot mg R0 R1)). Qed.
Lemma carry_F1 mg : rOK mg -> rOK (mg+1) -> slotF1 P mg F1 (trailRuns [gap]).
Proof.
 intros R0 R1 q s Q Lim A. destruct (lin3xz1_plain.facts d r x i H) as (Big & _). destruct gap_size as (_ & Gb & Gr).
 destruct (lin3xz6_read.gap_read1 mg P gap q s R0 R1 ltac:(lia) Gr Gb Q Lim A) as (o & l & e & S1 & S2 & S3). exists o,l,e,(q+1). split;[exact S1|]. split;[exact S2|]. split;[lia|]. split;[lia|exact S3].
Qed.
(* the visit: R is the ledger of the row above before its extra visit, U after it *)
Theorem carry_visit1 A R U z c : (dM d<y)%Z -> lin3e774_inside.trainPrice d y -> lin3e769_ready.slotReady P y g -> (0<=lin3e230_cost.thirdGap P gf)%Z ->
 lin3e672_lean.walks (Pnx P) (lin3e525_tick.further P y g gf) [] R [] U ->
 lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c -[tm]->* dst /\ A (lin3e766_roll.afterPasses d r (S x) (x/2) (S x) (trailRuns [gap] U)) (S x) [] dst.
Proof.
 intros Q Tp Sl Rm Up Fl Wk Sa Rt. pose proof H as (_ & _ & Rdy & X12 & _ & Tl & _).
 destruct (lin3xu8_visit.carry_visit A d r i x (S x) R z c U Fl Wk ltac:(lia) phase0 Rdy (conj Q Tl) Tp Sl Rm Up Sa Rt) as (dst & Run & Out). exists dst. split;[exact Run|].
 unfold lin3f27_link.rowRuns in Out. rewrite (lin3xd7_spent.half_evenS x even0) in Out. exact Out.
Qed.
Theorem carry_walk mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+lin3f27_link.rowGrow d r x (S x)+4<=limit P ->
 walkB mg P (fr,3) (lin3xz1_walk.edgeF FE F1 fr,3) lo hi (lin3f27_link.rowGrow d r x (S x)) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) (S x) (trailRuns [gap] T)).
Proof. exact (lin3xz1_plain.edge_walk d r x i H _ _ _ carry_E carry_F1 mg fr lo hi). Qed.
Theorem carry_raised mg fr lo hi : lin3exv_edge.spentMark d r (S x) -> lin3e716_turn.digitOK d r (S x) -> fr<>FV -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+lin3f27_link.rowGrow d r x (S (S x))+4<=limit P ->
 walkB mg P (fr,3) (FE,3) lo hi (lin3f27_link.rowGrow d r x (S (S x))) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) (S (S x)) (trailRuns [gap] T)).
Proof. exact (lin3xz1_plain.edge_raised d r x i H _ _ carry_E mg fr lo hi). Qed.
End Carry.

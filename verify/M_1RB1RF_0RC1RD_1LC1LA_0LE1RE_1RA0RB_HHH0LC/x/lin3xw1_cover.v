(* lin3xw1_cover (stage lin3xw1): THE CHILD COVER AFTER THE STOP.
   kid_head       : the child's root, with a row two that is not carry and has five dates of room -> KidHead (root and row two as arguments of the child product), or a named gap of the root.
   kid_rows_cover : rows three and up as the product's row argument (KidRowsG), any floor, any front below, or KIDROWS k.
   kid_parts_cover: all three arguments, or KIDGAP k.
   kid_short_cover: the root behind the shorter child, over a MissK stop: everything but the stop, or a gap of the rows.
   kid_rest_cover : level k = z+7, k = 0 mod 4 -> kidRest StopM (everything after the child's stop, lin3ya1_cover's hypothesis) or KIDGAP k.
   kid_or_gap     : NOTHING ASSUMED: the machine's step kidStep, or a named gap of the stop or of what follows it.  child_step : the same as stepAt k.
   stop_empty_at_miss, parts_not_miss : at a missing root StopM is true for no reason, and KidParts is false.
   kid_owes       : the same as the child clause of lin3ya1_cover.owesR with GH := KIDGAP.
   KIDGAP is a disjunction of 16 named predicates; each is a statement about integers of the level (dates, deadlines, prices, contact, residues mod 4).  No level cap, no number width, no boolean test as a premise.
   Not a statement that the machine never halts, and it does not say that a level in a gap fails. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3e696_law lin3e257_measured lin3exk_law lin3e42_fast lin3ya4_short lin3ex1_levels lin3i22_rear lin3v05_end lin3xw1_rows lin3xw1_two lin3xw1_gone lin3xv6_cover lin3xv6_kind lin3xv6_link lin3xu0_row lin3xu0_state lin3xv2_cover lin3xv2_kid lin3xv1_kidm lin3xt7_root lin3i08_join lin3w22_mid lin3e774_residue lin3e772_index lin3ya4_prop lin3ya4_prod lin3ya4_genp lin3ya0_free lin3ya1_cond lin3ya1_parts lin3ya1_gaps lin3ya1_all lin3ya1_cover lin3ya8_z_xu1_kid lin3ya8_z_xs4_kid lin3xs6_z_x32_frame lin3x32_frame lin3x05_shape lin3x05_guard lin3e695_law lin3e696_last lin3e670_initial lin3e671_law lin3e786_switch lin3w43_face lin3ex4_kid lin3e259_index lin3ya0_width lin3v23_rows lin3v23_head.
From Coq Require Import List Arith Lia ZArith.
From L3 Require Import lin3e221_loop lin3e41_tow lin3e20_zone lin3e9_unit lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xw1_rows lin3xw1_two.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation upperP := lin3e223_place.upperP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation A k := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Local Notation StopM := lin3ya8_z_xu1_kid.StopM.
Local Opaque tollL AP lin3e573_order.valueAt wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
(* THE GAPS.  GAP_miss, GAP_edge, GAP_spent_high, GAP_carry_high, ROWGAP_date are lin3xv6_cover's own (rows 0 .. k-5, route-free); KID_mid_one is lin3xv2_cover.GAP_mid_one. *)
(* a leaning row, AP < price < toll, any row: the VISIT is proved for every route (lin3xv4_visit.lean_visit); the child's reading of the leaning row and its arrival are owed *)
Definition KID_lean (k:nat) : Prop := GAP_miss k.
(* row three unpaid at an even date: the rows above it move one place (lin3e768_choose.extra); every child row law asks extra k = false *)
Definition KID_three_even (k:nat) : Prop := rU k 1<>rM k 1 /\ (price k 1<rowToll k 1)%Z /\ rU k 1 mod 2=0.
Definition KID_carry_up (k:nat) : Prop := GAP_carry_up k.
Definition KID_two_carry (k:nat) : Prop := carries k 0.
Definition KID_two_near (k:nat) : Prop := rM k 0<rU k 0+5.
(* root *)
Definition KID_mid_one (k:nat) : Prop := lin3xv2_cover.GAP_mid_one k.
Definition KID_occ_one (k:nat) : Prop := rootDate k mod 4=1 /\ (16*X k<A k /\ contact k<=AP (upperP k))%Z /\ ~lin3exk_law.shorted k.
(* 352 X < 15 A <= 472 X: the root behind the shorter child; root law proved (lin3ya4_genp.gen_short) but over MissK stops, not StopM: see kid_short_cover *)
Definition KID_short_one (k:nat) : Prop := rootDate k mod 4=1 /\ lin3exk_law.shorted k.
Definition KID_occ_three (k:nat) : Prop := rootDate k mod 4=3 /\ (16*X k<A k /\ contact k<=AP (upperP k))%Z.
Definition KID_miss (k:nat) : Prop := ~lin3e695_law.rootFirst k (rootDate k) /\ (AP (upperP k)<contact k<tollL (upperP k))%Z.
(* root and row two together: the occupied root at C = 3 mod 4 reads row two one call later *)
Definition KID_K3 (k:nat) : Prop := rootDate k mod 4=3 /\ (A k<=16*X k /\ contact k<=AP (upperP k))%Z /\ ~paid k 0.
Definition KID_K3_tall (k:nat) : Prop := rootDate k mod 4=3 /\ (A k<=16*X k /\ contact k<=AP (upperP k))%Z /\ paid k 0 /\ rU k 0/2<wideMarker (lin3xu0_row.rD k 0) (lin3xu0_row.rR k 0) (rU k 0)+2.
Definition KIDROWS (k:nat) : Prop := KID_lean k \/ GAP_edge k \/ GAP_spent_high k \/ GAP_carry_high k \/ KID_three_even k \/ KID_carry_up k \/ ROWGAP_date k.
Definition KIDTWO (k:nat) : Prop := KID_two_carry k \/ KID_two_near k.
Definition KIDROOT (k:nat) : Prop := KID_mid_one k \/ KID_occ_one k \/ KID_short_one k \/ KID_occ_three k \/ KID_miss k.
Definition KIDPAIR (k:nat) : Prop := KID_K3 k \/ KID_K3_tall k.
Definition KIDGAP (k:nat) : Prop := KIDROWS k \/ KIDTWO k \/ KIDROOT k \/ KIDPAIR k.
Lemma dates_dec k : topDates k \/ ~topDates k.
Proof.
 unfold topDates,paid. destruct (Nat.eq_dec (rU k (k-7) mod 4) 2);[|right;tauto]. destruct (Nat.eq_dec (rU k (k-6) mod 4) 3);[|right;tauto]. destruct (Nat.eq_dec (rU k (k-5) mod 4) 1);[|right;tauto].
 destruct (Nat.eq_dec (rU k (k-5)) (rM k (k-5)));[|right;tauto]. destruct (Nat.eq_dec (rU k (k-7)) (rM k (k-7)));[left;tauto|]. destruct (Z_le_gt_dec (rowToll k (k-7)) (price k (k-7)));[left;tauto|right;intros (_ & _ & _ & [H|(_ & H)] & _);[contradiction|lia]].
Qed.
Lemma short_dec k : lin3exk_law.shorted k \/ ~lin3exk_law.shorted k.
Proof. unfold lin3exk_law.shorted. match goal with |- (?a < ?b)%Z /\ (_ <= ?c)%Z \/ _ => destruct (Z_lt_ge_dec a b),(Z_le_gt_dec b c) end;[left;split;assumption|right;intros (_ & H);lia|right;intros (H & _);lia|right;intros (H & _);lia]. Qed.
Section Kid.
Context {wdt:lin3ya0_width.Width}.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Lemma k7d : 7<=k. Proof. clear -Kz. lia. Qed.
(* every row is good, or one of them is in a gap (lin3xv6_cover.all_good, which carries the premise "pinch or fold") *)
Theorem kid_good len : len+4<=k -> (forall i,i<len -> Good k i) \/ GAP_miss k \/ GAP_edge k \/ GAP_spent_high k \/ GAP_carry_high k \/ ROWGAP_date k.
Proof.
 pose proof k7d as K. assert (C2:24<=C) by (pose proof (lin3x05_shape.root_big n z Kz) as B;clear -B;lia).
 induction len as [|len IH];intro Ln;[left;intros i I;lia|]. destruct (IH ltac:(lia)) as [G|G];[|right;exact G].
 assert (H:forall i,len=S i -> 13<=rU k i) by (intros i ->;exact (proj1 (G i ltac:(lia)))). assert (J:len+5<=k) by lia.
 destruct (fact_of k len K ltac:(lia) C2 H) as [Q|[Q|[Q|[Q|[Q|(U13 & F)]]]]];
  [do 5 right;left;exists len;exact (conj J Q)|right;left;exists len;exact (conj J Q)|do 2 right;left;exists len;exact (conj J Q)|do 3 right;left;exists len;exact (conj J Q)|do 4 right;left;exists len;exact (conj J Q)|].
 left. intros i I. destruct (Nat.eq_dec i len) as [->|Ne];[|apply G;lia]. exact (conj U13 (conj F (zero_low k len K ltac:(lia) C2 H))).
Qed.
Theorem kid_none_up len : 2+len+4<=k -> (forall i,2<=i<2+len -> kindOf k i<>Carry) \/ KID_carry_up k.
Proof.
 induction len as [|len IH];intro Ln;[left;intros i I;lia|]. destruct (IH ltac:(lia)) as [G|G];[|right;exact G].
 destruct (kind_dec (kindOf k (2+len)) Carry) as [E|E];[right;exists (2+len);split;[lia|split;[lia|exact (proj1 (kind_carry _ _) E)]]|].
 left. intros i I. destruct (Nat.eq_dec i (2+len)) as [->|Ne];[exact E|exact (G i ltac:(lia))].
Qed.
(* ROWS THREE AND UP, and row two's good fact *)
Theorem kid_rows_cover : (Good k 0 /\ forall la lb mg fr,(22<=mg<=23)%Z -> lin3e786_test.secondOK k=true -> lin3ya4_genp.KidRowsG n0 z la lb mg fr) \/ KIDROWS k.
Proof.
 pose proof k7d as K. unfold KIDROWS,KID_lean. destruct (kid_good (3+z) ltac:(clear -Kz;lia)) as [G|G];[|right;tauto]. destruct (kid_none_up (S z) ltac:(clear -Kz;lia)) as [N|N];[|right;tauto].
 destruct (dates_dec k) as [D|D];[|right;unfold ROWGAP_date;tauto].
 assert (T:(kindOf k 1<>Spent /\ kindOf k 1<>Carry) \/ KID_three_even k).
 { unfold KID_three_even. destruct (kindOf k 1) eqn:E;try (left;split;discriminate);right.
   all:assert (Q:rU k 1<>rM k 1) by (intro Q;pose proof (proj2 (tie_kind k 1) Q) as Q';rewrite E in Q';discriminate).
   all:assert (P:(price k 1<rowToll k 1)%Z) by (destruct (Z_lt_ge_dec (price k 1) (rowToll k 1)) as [L|L];[exact L|exfalso;pose proof (proj2 (kind_paid k 1) (conj Q (Z.ge_le _ _ L))) as Q';rewrite E in Q';discriminate]).
   all:split;[exact Q|split;[exact P|]];destruct (G 1 ltac:(clear;lia)) as (_ & F & _);rewrite E in F;exact (proj1 (proj1 F)). }
 destruct T as [(N3 & N4)|T];[|right;tauto]. left. split;[exact (G 0 ltac:(clear;lia))|]. intros la lb mg fr Mg S2.
 refine (kid_rows la lb n0 z mg fr Kz Z1 S2 _ N3 D Mg). intros i I. split;[exact (G i ltac:(clear -I;lia))|]. destruct (Nat.eq_dec i 1) as [->|Ne];[exact N4|exact (N i ltac:(clear -I Ne;lia))].
Qed.
(* THE ROOT AND ROW TWO *)
Lemma even_marker c : c mod 2=0 -> lin3e259_index.markerAt 2 c=c/2.
Proof. intro E. unfold lin3e259_index.markerAt. pose proof (Nat.div_mod_eq c 2) as D. rewrite E in D. cbn [Nat.sub Nat.add]. symmetry. apply (Nat.div_unique (c+1) 2 (c/2) 1);lia. Qed.
(* the arguments of the child product: root and row two apart, except for the occupied root at C = 3 mod 4, which reads row two one call later (they are one argument there) *)
Definition KidHead : Prop := exists fi mg fr3,(22<=mg<=23)%Z /\ lin3e786_test.secondOK k=true /\
 ((exists fr,lin3ya4_prop.RootKid n fi fr /\ lin3ya4_prop.TwoKid n mg fr3) \/ (C mod 4=3 /\ lin3ya4_prop.HeadK n fi lin3v23_rows.lowaS lin3v23_head.lowbZ mg fr3)).
Theorem kid_head : Good k 0 -> KidHead \/ KIDTWO k \/ KIDROOT k \/ KIDPAIR k.
Proof.
 intro G. pose proof k7d as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & C20 & Cq & Big). pose proof (lin3ya1_gaps.scale64 k K) as P64. pose proof (lin3xv2_cover.X_big n0 z Kz) as XB.
 unfold KIDTWO,KIDROOT,KIDPAIR.
 destruct (kind_dec (kindOf k 0) Carry) as [Cy|Nc];[right;left;left;exact (proj1 (kind_carry _ _) Cy)|].
 destruct (Nat.lt_ge_cases (rM k 0) (rU k 0+5)) as [Nr|Far];[right;left;right;exact Nr|].
 pose proof (two_ok k K G Nc Far) as S2. destruct (two_kid n z Kz G Nc Far) as (mg & fr3 & Mg & Two).
 assert (Fin:forall fi,(exists fr,lin3ya4_prop.RootKid n fi fr) -> KidHead).
 { intros fi (fr & Ro). exists fi,mg,fr3. split;[exact Mg|]. split;[exact S2|]. left. exists fr. exact (conj Ro Two). }
 destruct (lin3xv2_cover.first_dec k C) as [F|NF];[left;exact (Fin true (lin3ya4_prop.root_first n K C12 Cq F))|].
 assert (Fu:lin3e696_last.rootFull k C <-> (tollL (upperP k)<=contact k)%Z) by (unfold lin3e696_last.rootFull,contact;cbv zeta;rewrite lin3i08_join.root_scale;reflexivity).
 destruct (Z_le_gt_dec (tollL (upperP k)) (contact k)) as [T|T].
 { pose proof (proj2 Fu T) as Fl. left. apply (Fin false). apply (lin3ya4_prop.root_extra n false K C12 Cq NF Fl).
   destruct (lin3ya4_prop.mod4 C) as [M|[M|[M|M]]];[exfalso|left;exact M|exfalso|right;exact M].
   all:apply NF;left;unfold lin3e696_last.rootFull in Fl;cbv zeta in Fl;rewrite even_marker in Fl;[exact Fl|].
   all:pose proof (Nat.div_mod_eq C 4) as D4;rewrite M in D4;symmetry.
   - apply (Nat.mod_unique C 2 (2*(C/4)) 0);[clear;lia|clear -D4;lia]. - apply (Nat.mod_unique C 2 (2*(C/4)+1) 0);[clear;lia|clear -D4;lia]. }
 destruct (Z_le_gt_dec (contact k) (AP (upperP k))) as [XA|XA];[|right;right;left;do 4 right;split;[exact NF|clear -XA T;lia]].
 destruct (Nat.eq_dec (C mod 2) 0) as [Ev|Od].
 { left. apply (Fin false). apply (lin3ya4_prop.root_void n false K C12 Cq (conj Ev XA)).
   clear -Ev. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). lia. }
 assert (O:C mod 2=1) by (clear -Od;pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia). clear Od.
 assert (M4:C mod 4=1 \/ C mod 4=3) by (clear -O;pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 4 ltac:(lia));lia).
 pose proof (lin3xv2_kid.occ_gap_always k K P64 O) as Og.
 destruct (Z_le_gt_dec (A k) (16*X k)) as [A16|A16].
 2:{ right. right. left. destruct M4 as [M|M];[|do 3 right;left;split;[exact M|split;[clear -A16;lia|exact XA]]].
     destruct (short_dec k) as [Sh|Sh];[do 2 right;left;exact (conj M Sh)|right;left;split;[exact M|split;[split;[clear -A16;lia|exact XA]|exact Sh]]]. }
 pose proof (lin3xt7_root.occ_tri k O A16) as Tri.
 destruct M4 as [M|M].
 - destruct Tri as [L|[Mi|H]].
   + destruct (lin3ya4_prod.occ_one_facts n lin3y03_num.Low K M (or_introl eq_refl) L) as (Ca & Cc & En). left. apply (Fin false). exists lin3f27_link.F1. exact (lin3ya4_prop.root_occ n false K C12 Cq M Ca Cc En Og).
   + right. right. left. left. split;[exact M|]. unfold lin3w22_mid.midBand,lin3e774_residue.middle,lin3e774_residue.scale,lin3e772_index.chargeAt in Mi. rewrite lin3i08_join.root_scale in Mi. exact Mi.
   + destruct (lin3ya4_prod.occ_one_facts n lin3y03_num.High K M (or_intror eq_refl) H) as (Ca & Cc & En). left. apply (Fin false). exists lin3f27_link.F1. exact (lin3ya4_prop.root_occ n false K C12 Cq M Ca Cc En Og).
 - assert (A16':(A k<=16*X k /\ contact k<=AP (upperP k))%Z) by (split;[exact A16|exact XA]).
   destruct (kind_dec (kindOf k 0) Paid) as [Pd|Pd];[|right;right;right;left;split;[exact M|split;[exact A16'|intro Q;exact (Pd (proj2 (kind_paid _ _) Q))]]].
   destruct (Nat.lt_ge_cases (rU k 0/2) (wideMarker (lin3xu0_row.rD k 0) (lin3xu0_row.rR k 0) (rU k 0)+2)) as [Ta|Ta];[right;right;right;right;split;[exact M|split;[exact A16'|split;[exact (proj1 (kind_paid _ _) Pd)|exact Ta]]]|].
   destruct (two_paid k K G Far Pd) as (St & _).
   assert (RP:exists r,(r=lin3y03_num.Low \/ r=lin3y03_num.Mid \/ r=lin3y03_num.High) /\ lin3y03_num.rootP k r) by (destruct Tri as [L|[Mi|H]];[exists lin3y03_num.Low|exists lin3y03_num.Mid|exists lin3y03_num.High];(split;[tauto|assumption])).
   destruct RP as (r & R & RP). destruct (lin3ya4_prod.occ_three_facts n z r Kz P64 M R RP St) as (Ca & Cc & En).
   destruct (two_late n z Kz G Pd Far Ta M C20 Cc) as (_ & mg' & fr' & Mg' & Sec & E1 & E2). subst mg' fr'. left.
   exists false. do 2 eexists. split;[exact Mg'|]. split;[exact S2|]. right. split;[exact M|]. exact (lin3ya4_prop.head_occ_three n z false Kz C12 Cq M Ca Cc En Og St Sec).
Qed.
(* THE COVER IN THE ARGUMENTS OF THE CHILD PRODUCT (lin3ya4_genp.gen_product / gen_level): root, row two, rows; the stop is the fourth and is not mentioned *)
Definition KidParts : Prop := exists fi mg fr3,
 (exists fr,lin3ya4_prop.RootKid n fi fr /\ lin3ya4_prop.TwoKid n mg fr3 /\ lin3ya4_genp.KidRowsG n0 z lin3ya4_prop.none lin3ya4_prop.none mg fr3) \/
 (C mod 4=3 /\ lin3ya4_prop.HeadK n fi lin3v23_rows.lowaS lin3v23_head.lowbZ mg fr3 /\ lin3ya4_genp.KidRowsG n0 z lin3v23_rows.lowaS lin3v23_head.lowbZ mg fr3).
Theorem kid_parts_cover : KidParts \/ KIDGAP k.
Proof.
 unfold KIDGAP. destruct kid_rows_cover as [(G & Rw)|R];[|right;left;exact R].
 destruct (kid_head G) as [(fi & mg & fr3 & Mg & S2 & [(fr & Ro & Tw)|(M & Hd)])|R];[| |right;right;exact R];left;exists fi,mg,fr3.
 - left. exists fr. exact (conj Ro (conj Tw (Rw _ _ mg fr3 Mg S2))).
 - right. exact (conj M (conj Hd (Rw _ _ mg fr3 Mg S2))).
Qed.
(* NON-VACUITY.  StopM is three implications from the root's class.  At a missing root no premise holds, so StopM is true there for every hh, cb and says nothing about the stop: the missing root is therefore a named gap of its own (KID_miss), and KidParts, whose root cases contain the premise they use, fails there. *)
Lemma miss_class : KID_miss k -> ~lin3e696_law.rootCase k C /\ (AP (upperP k)<contact k)%Z.
Proof.
 intros (NF & Lo & Hi). split;[|exact Lo]. intros [F|[F|F]];[exact (NF F)| |].
 - unfold lin3e696_last.rootFull in F. cbv zeta in F. rewrite lin3i08_join.root_scale in F. change (tollL (upperP k)<=contact k)%Z in F. clear -F Hi. lia.
 - destruct F as (_ & F). change (contact k<=AP (upperP k))%Z in F. clear -F Lo. lia.
Qed.
Theorem stop_empty_at_miss : KID_miss k -> forall hh cb,StopM n hh cb.
Proof.
 intros M hh cb. destruct (miss_class M) as (N & Lo). split;[intro R;exfalso;exact (N R)|]. split;[|intro F;exfalso;exact (N (or_introl F))].
 intros _ Ca. exfalso. rewrite lin3i08_join.root_scale in Ca. clear -Ca Lo. lia.
Qed.
Theorem parts_not_miss : KidParts -> ~KID_miss k.
Proof.
 intros (fi & mg & fr3 & H) M. destruct (miss_class M) as (N & Lo).
 assert (Oc:~(contact k<=AP (dP (lin3e257_measured.lowD k 3)))%Z) by (rewrite lin3i08_join.root_scale;clear -Lo;lia).
 destruct H as [(fr & Ro & _)|(_ & Hd & _)].
 - destruct Ro as [(R & _)|[(_ & Ca & _)|(_ & F & _)]];[exact (N R)|exact (Oc Ca)|exact (N (or_introl F))].
 - destruct Hd as [(R & _)|[(_ & Ca & _)|(_ & F & _)]];[exact (N R)|exact (Oc Ca)|exact (N (or_introl F))].
Qed.
(* what follows the stop, as the step read from StopM, for any width *)
Theorem kid_after_stop : k mod 4=0 -> KidParts -> forall hh cb src,StopM n hh cb -> c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src.
Proof.
 intros K4 (fi & mg & fr3 & [(fr & Ro & Tw & Rw)|(_ & Hd & Rw)]) hh cb src St Start Nx.
 - exact (lin3ya4_genp.gen_product n0 z fi hh cb fr mg fr3 src Kz K4 Z1 (lin3ya4_prop.stop_all n fi hh cb St) Ro Tw Rw Start Nx).
 - exact (lin3ya4_genp.gen_level n0 z fi hh cb _ _ mg fr3 src Kz K4 Z1 (lin3ya4_prop.stop_all n fi hh cb St) Hd Rw Start Nx).
Qed.
(* THE ROOT BEHIND THE SHORTER CHILD (KID_short_one) with a stop of the kind its law asks (MissK): root, row two and rows are covered; only the stop is not *)
Theorem kid_short_cover : k mod 4=0 -> KID_short_one k ->
 (forall hh cb src,lin3ya4_short.MissK n hh cb -> c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src) \/ KIDROWS k \/ KIDTWO k.
Proof.
 intros K4 (M & Sh). pose proof k7d as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _ & Cq & _). unfold KIDTWO.
 destruct kid_rows_cover as [(G & Rw)|R];[|right;left;exact R].
 destruct (kind_dec (kindOf k 0) Carry) as [Cy|Nc];[right;right;left;exact (proj1 (kind_carry _ _) Cy)|].
 destruct (Nat.lt_ge_cases (rM k 0) (rU k 0+5)) as [Nr|Far];[right;right;right;exact Nr|].
 pose proof (two_ok k K G Nc Far) as S2. destruct (two_kid n z Kz G Nc Far) as (mg & fr3 & Mg & Two). left. intros hh cb src St Start Nx.
 exact (lin3ya4_genp.gen_short n0 z hh cb mg fr3 src Kz K4 Z1 C12 Cq M Sh St Two (Rw _ _ mg fr3 Mg S2) Start Nx).
Qed.
End Kid.
(* AT THE CHAIN'S WIDTH: lin3ya1_cover's hypothesis on the child *)
Theorem kid_rest_cover n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=0 -> lin3ya1_parts.kidRest StopM n0 z \/ KIDGAP (level (S n0)).
Proof.
 intros Kz Z1 K4. destruct (@kid_parts_cover n0 z Kz Z1) as [Pt|G];[left|right;exact G].
 intros hh cb St src Start En. destruct (kid_after_stop n0 z Kz Z1 K4 Pt hh cb src St Start En) as (dst & Run & Le). exists dst. split;[exact Run|exact (lin3ya0_free.seam_old (S n0) z dst Le)].
Qed.
(* THE CHILD LEVEL WITH NOTHING ASSUMED (the shape of lin3ya1_open.pinch_fold_or_gap): an actual run of the machine from the level's entry to the line entry, or a named gap of the stop (lin3ya1_cover.kidGap) or of what follows it (KIDGAP) *)
Theorem kid_or_gap n0 z : level (S n0)=z+7 -> 1<=z -> level (S n0) mod 4=0 -> lin3ya1_cond.kidStep n0 z \/ lin3ya1_cover.kidGap (level (S n0)) \/ KIDGAP (level (S n0)).
Proof.
 intros Kz Z1 K4. destruct (kid_rest_cover n0 z Kz Z1 K4) as [R|G];[|right;right;exact G].
 destruct (lin3ya1_cover.kid_covered n0 z Kz K4) as [(hh & cb & St)|G];[left;exact (R hh cb St)|right;left;exact G].
Qed.
(* the child clause of lin3ya1_cover.owesR, no hypothesis *)
Theorem kid_owes GW GL GT k : 9<=k -> k mod 4=0 -> lin3ya1_cover.owesR GW KIDGAP GL GT k.
Proof.
 intros K K4. assert (E:level (S (k-5))=k) by (unfold level;clear -K;lia). unfold lin3ya1_cover.owesR. rewrite K4.
 pose proof (kid_rest_cover (k-5) (k-7) ltac:(rewrite E;clear -K;lia) ltac:(clear -K;lia) ltac:(rewrite E;exact K4)) as H. rewrite E in H. exact H.
Qed.
(* the same in the level k: its step, or a named gap of the stop (lin3ya1_cover.kidGap) or of what follows it *)
Theorem child_step k : 9<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k \/ lin3ya1_cover.kidGap k \/ KIDGAP k.
Proof.
 intros K K4. pose proof (lin3ya1_cover.owesR_step (fun _=>False) KIDGAP (fun _=>False) (fun _=>False) k K (kid_owes _ _ _ k K K4)) as H.
 unfold lin3ya1_cover.openGap in H. rewrite K4 in H. tauto.
Qed.

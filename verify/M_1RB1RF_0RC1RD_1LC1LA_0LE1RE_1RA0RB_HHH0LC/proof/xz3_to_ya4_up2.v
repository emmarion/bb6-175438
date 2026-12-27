(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land
 e259_to_i38_budget e307_to_xi2_seed e30_to_e40_chk e343_to_e695_law e38_to_e772_index e39_to_w08_pow e437_to_e566_core e445_to_i49_final
 e448_to_f23_slots e491_to_e706_join e565_to_exv_law e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit e674_to_i47_put e708_to_x04_series
 e714_to_x04_gap e742_to_v05_band e772_to_xu8_three ex4_to_xf1_pass ex7_to_ya4_car2 exv_to_yb1_paid f17_to_h93_rows f29_to_v23_size f55_to_w32_cstop
 i04_to_v06_grow v19_to_w37_seed w22_to_xh1_guard x12_to_yb7_date x48_to_xt6_reg xi2_to_xu0_walk xq3_to_ya4_car3 xs7_to_xw4_visit xv4_to_ya4_high0
 xw1_to_xx7_cover xw1_to_ya4_car1 xx7_to_xy4_state xy4_to_ze1_read xy4_to_zh5_dates xy6_prod_to_prod xy6_to_ze2_read xy7_to_xz3_high ya4_to_ya4_wide1
 ya4_to_ze2_short.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation limit := lin3e714_train.limit.
Local Notation link := lin3xy6_walk.link.
Local Notation wideRow := lin3xy4_gate.wideRow.
Local Notation room := lin3xy6_rows.room.
Local Notation Raised := lin3xy6_rows.Raised.
Local Notation F1 := lin3f27_link.F1.

Module lin3yb8_row.
(* A carrying row of the child at every price with 15 A <= 352 tops, any row index, as a state of the rows walk.
   GoodW k j st : lin3xy6_rows.GoodK, or the row is lin3xy4_gate.wideRow and st is the carrying state Old (Reg Carry). The tape is the one of Carry; its
   Fact, which stops at 5.5 tops, is not asked.
   wide_link : the child's register walks such a row from any front to front FE (slot: lin3ya4_wide0.slot_wide, walk: lin3xy6_walk.law_link). row_linkW :
   any row in a GoodW state is a link. conv : the state read as a lin3xy4_state state, for the entry. *)
Import lin3e221_loop lin3e41_tow lin3e42_fast lin3e9_unit lin3e20_zone lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link
 lin3xv6_cover lin3xv4_state lin3ya6_lcover lin3xx7_state.
Local Notation rR := lin3xu0_row.rR.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation slot0 := lin3xy6_law.slot0.
Local Notation GoodK := lin3xy6_rows.GoodK.
Local Notation knext := lin3xy6_rows.knext.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate
 lin3e729_caller.returnFields.
Definition GoodW k j (st:xstate) : Prop := GoodK k j st \/ (wideRow k j /\ st=Old (Reg Carry)).
(* Every carrying state is such a row. *)
Theorem carry_wide k j st : GoodW k j st -> xCarry st=true -> wideRow k j.
Proof.
 intros [(G & _)|(W & _)] E;[|exact W]. pose proof (lin3xx7_cover.factX k j _ G) as F. rewrite (carry_is _ E) in F. destruct F as (Ev & M4 & _ & Ch). exact (conj Ev (conj M4 Ch)).
Qed.
Lemma good_calm k j st : GoodW k j st -> xCarry st=false -> GoodK k j st.
Proof. intros [G|(_ & E)] C;[exact G|rewrite E in C;discriminate C]. Qed.
Lemma link_ext mg mg' P P' fr fo lo hi g B B' : (forall T,B T=B' T) -> link mg mg' P P' fr fo lo hi g B -> link mg mg' P P' fr fo lo hi g B'.
Proof. intros E A q s Q H. destruct (A q s Q H) as (o & l & e & q1 & R1 & M1 & W1 & D1). exists o,l,e,q1. split;[exact R1|]. split;[exact M1|]. split;[exact W1|]. intro T. rewrite <-E. exact (D1 T). Qed.
Theorem wide_link k j mg f lo hi : 7<=k -> j+4<=k -> wideRow k j -> rOK mg -> 64<=lo -> Z.to_nat (mg-536870912)+(Pnx (dP (rD k j))+37)<=lo -> hi+rowGrow (rD k j) (rR k j) (rU k j) (rM k j)+4<=limit (dP (rD k j)) ->
 link mg (mg+1) (dP (rD k j)) (Pnx (dP (rD k j))) f FE lo hi (rowGrow (rD k j) (rR k j) (rU k j) (rM k j)) (lin3f27_fold.rowsRuns [rowV k j false Carry]).
Proof.
 intros K J W R0 L64 Lo Hi.
 assert (Sl:slot0 1 (4*dP (rD k j)+13) (dP (rD k j)) mg FE (lin3e729_slots.slotRuns (dP (rD k j)) (lin3xu0_walk.bareSlot k j))).
 { intros y s Y Lim H. exact (lin3ya4_wide0.slot_wide k j K J W mg R0 y s Y ltac:(lia) H). }
 refine (link_ext _ _ _ _ _ _ _ _ _ _ _ (fun T=>eq_sym (lin3ya4_wide0.law_carry k j W false T)) _).
 exact (lin3xy6_walk.law_link k j K J _ FE 1 mg f lo hi (proj1 W) ltac:(lia) Sl R0 L64 (Nat.le_trans _ _ _ Lo (Nat.le_add_r _ _)) Hi).
Qed.
Section Walk.
Variable n0 : nat.
Local Notation k := (level (S n0)).
Theorem row_linkW j b st mg f lo hi : 7<=k -> j+4<=k -> GoodW k j st -> Raised k j b f st -> (1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx (dP (rD k j))+37)<=lo -> hi+room k j b+4<=limit (dP (rD k j)) ->
 exists mg',(mg+1<=mg'<=mg+2)%Z /\ link mg mg' (dP (rD k j)) (Pnx (dP (rD k j))) f (knext k j f st) lo hi (room k j b) (xrowB k j b st).
Proof.
 intros K J [G|(W & ->)] Rs M1 L64 Lo Hi;[exact (lin3xy6_rows.row_link k j b st mg f lo hi K J G Rs M1 L64 Lo Hi)|].
 destruct b;[destruct (Rs eq_refl) as (E & _);discriminate E|]. unfold lin3xy6_rows.room,lin3xu0_level.cost in *. rewrite Nat.add_0_r in *.
 exists (mg+1)%Z. split;[lia|]. exact (wide_link k j mg f lo hi K J W ltac:(unfold lin3f10_guard.rOK;lia) L64 ltac:(lia) Hi).
Qed.
(* The entry *)
Definition conv i (st:xstate) : lin3xy4_state.xstate := match st with
 | Old (Reg Carry) => lin3xy4_state.Any true (fun b T=>lin3f27_fold.rowsRuns [rowV k i b Carry] T) (fun _=>FE)
 | Old s => lin3xy4_state.Old s
 | Law Sl f => lin3xy4_state.Any false (fun b T=>lin3xx7_law.lawRow k i (lim k i b) Sl T) (fun _=>f) end.
Lemma conv_fact i st : 7<=k -> i+5<=k -> GoodW k i st -> lin3xy4_state.xFact k i (conv i st).
Proof.
 intros K I G. destruct (xCarry st) eqn:C.
 - pose proof (carry_wide k i st G C) as W. rewrite (carry_is _ C). exact (lin3xy4_rows.any_wide n0 i (PeanoNat.Nat.lt_le_incl _ _ K) I W).
 - pose proof (good_calm k i st G C) as ((U13 & Gx) & _). pose proof (lin3xx7_cover.factX k i st (conj U13 Gx)) as F. destruct st as [s|Sl f].
   + assert (Ns:s<>Reg Carry) by (intro E;rewrite E in C;discriminate C). destruct s as [s|];[destruct s;try exact (conj F Ns);destruct (Ns eq_refl)|exact (conj F Ns)].
   + destruct Gx as (Lf & E3). exact (lin3xy4_rows.any_law n0 i Sl f (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) Lf E3).
Qed.
End Walk.
End lin3yb8_row.

Module lin3xz3_rows.
(* The row states of the child, a law with its own walk.
   GoodF k j st : an old state as in lin3yb8_row.GoodW, or a law of the row (lin3xx7_cover.GoodX) with lin3xz3_zero.ChildF; a law of the child needs only
   its ChildF.
   good_W : GoodW is GoodF; carry_F, calm_F : a carrying state is lin3xy4_gate.wideRow, any other is GoodX; row_linkF : a row in such a state is a link;
   last_frontX : the front behind the top rows is F1. *)
Import lin3e221_loop lin3e41_tow lin3e42_fast lin3e9_unit lin3e20_zone lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link
 lin3xv6_cover lin3xv4_state lin3ya6_lcover lin3xx7_state.
Local Notation GoodX := lin3xx7_cover.GoodX.
Local Notation kidF := lin3xw1_row.kidF.
Local Notation knext := lin3xy6_rows.knext.
Local Notation klast := lin3xy6_rows.klast.
Local Notation GoodW := lin3yb8_row.GoodW.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate
 lin3e729_caller.returnFields.
Definition GoodF k j (st:xstate) : Prop := match st with Law Sl f => GoodX k j st /\ lin3xz3_zero.ChildF k j Sl f | Old _ => GoodW k j st end.
Lemma good_W k j st : 7<=k -> j+4<=k -> GoodW k j st -> GoodF k j st.
Proof.
 intros K J G. destruct st as [s|Sl f];[exact G|]. destruct G as [(G & Ev & Rd)|(_ & E)];[|discriminate E]. exact (conj G (lin3xz3_zero.child_even k j K J Sl f Ev Rd)).
Qed.
Lemma calm_F k j st : GoodF k j st -> xCarry st=false -> GoodX k j st.
Proof. intros G C. destruct st as [s|Sl f];[exact (proj1 (lin3yb8_row.good_calm k j _ G C))|exact (proj1 G)]. Qed.
Section Walk.
Variable n0 : nat.
Local Notation k := (level (S n0)).
Lemma carry_F j st : GoodF k j st -> xCarry st=true -> wideRow k j.
Proof. intros G C. destruct st as [s|Sl f];[exact (lin3yb8_row.carry_wide k j _ G C)|discriminate C]. Qed.
Theorem row_linkF j b st mg f lo hi : 7<=k -> j+4<=k -> GoodF k j st -> Raised k j b f st -> (1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx (dP (rD k j))+37)<=lo -> hi+room k j b+4<=limit (dP (rD k j)) ->
 exists mg',(mg+1<=mg'<=mg+2)%Z /\ link mg mg' (dP (rD k j)) (Pnx (dP (rD k j))) f (knext k j f st) lo hi (room k j b) (xrowB k j b st).
Proof.
 intros K J G Rs M1 L64 Lo Hi. destruct st as [s|Sl f0];[exact (lin3yb8_row.row_linkW n0 j b (Old s) mg f lo hi K J G Rs M1 L64 Lo Hi)|].
 destruct b;[destruct (Rs eq_refl) as (E & _);discriminate E|]. unfold lin3xy6_rows.room,lin3xu0_level.cost in *. rewrite Nat.add_0_r in *. destruct G as (_ & _ & _ & Lk & _).
 exists (mg+1)%Z. split;[lia|]. exact (Lk mg f lo hi ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) L64 (Nat.le_trans _ _ _ (ltac:(lia):Z.to_nat (mg-536870912)+(Pnx (dP (rD k j))+37)<=lo) (Nat.le_add_r _ _)) Hi).
Qed.
(* The entry. *)
Lemma conv_factF i st : 7<=k -> i+5<=k -> GoodF k i st -> lin3xy4_state.xFact k i (lin3yb8_row.conv n0 i st).
Proof.
 intros K I G. destruct st as [s|Sl f];[exact (lin3yb8_row.conv_fact n0 i _ K I G)|]. destruct G as ((U13 & Lf & E3) & _). exact (lin3xy4_rows.any_law n0 i Sl f (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) Lf E3).
Qed.
End Walk.
(* The last front: only the facts of the states are used *)
Theorem last_frontX k sts z j f : k=z+7 -> j<=z -> (forall i,z<=i<3+z -> GoodX k i (sts i)) -> topDates k -> klast k sts j (3+z-j) f=F1.
Proof.
 intros Kz Jz G (D0 & D1 & D2 & D3 & D4). assert (K:7<=k) by lia. replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
 replace (3+z-j) with ((z-j)+3) by lia. rewrite lin3xy6_rows.klast_app. replace (j+(z-j)) with z by lia. set (g:=klast k sts j (z-j) f). cbn [lin3xy6_rows.klast].
 pose proof (G z ltac:(lia)) as Ga. pose proof (G (S z) ltac:(lia)) as Gb. pose proof (G (S (S z)) ltac:(lia)) as Gc.
 assert (Oz:sts z=Old (kindE k z)).
 { destruct (sts z) as [s|Sl g0];destruct Ga as (_ & Q & _);[subst s;reflexivity|exfalso]. destruct Q as (Q1 & _ & Q2 & _). destruct D3 as [E3|E3];[lia|]. destruct E3 as (_ & E3). change (price k z<rowToll k z)%Z in Q2. lia. }
 assert (Ox:sts (S (S z))=Old (kindE k (S (S z)))).
 { destruct (sts (S (S z))) as [s|Sl g0];destruct Gc as (_ & Q & _);[subst s;reflexivity|exfalso]. destruct Q as (Q1 & _). lia. }
 rewrite Oz,Ox in *. destruct Ga as (Ua & _ & Ga). destruct Gc as (Uc & _ & Gc).
 assert (Fk:forall i,GoodE k i -> forall s,kindE k i=Reg s -> s=kindOf k i /\ Fact k i s).
 { intros i (_ & Gg & _) s E. destruct (leans_dec k i) as [L|L];[rewrite (kindE_lean k i L) in E;discriminate E|]. rewrite (kindE_reg k i L) in E. injection E as <-. split;[reflexivity|exact (proj1 (proj2 (Gg L)))]. }
 assert (Ka:kindE k z=Reg Tie \/ kindE k z=Reg Paid) by (destruct D3 as [E|E];[left;exact (tie_reg k z E)|right;exact (paid_reg k z (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) E)]).
 assert (A:knext k z g (Old (kindE k z))<>F1).
 { assert (Q:kidF k z g<>F1).
   { destruct Ka as [Ka|Ka];destruct (Fk z Ga _ Ka) as (E & F);rewrite E in F;rewrite (lin3xw1_rows.kidF_old k z g ltac:(clear - Ua;lia) ltac:(rewrite <-E;tauto) F),(lin3xw1_rows.slot_two (rU k z) 2 ltac:(clear - Ua;lia) D0);
      destruct (match kindOf k z with Tie => _ | _ => false end);discriminate. }
   destruct Ka as [Ka|Ka];rewrite Ka;exact Q. }
 assert (B:forall h,h<>F1 -> knext k (S z) h (sts (S z))=F1).
 { intros h Nh. destruct (sts (S z)) as [s|Sl g0];[|exact (proj2 (proj2 Gb) D1)]. destruct Gb as (Ub & Es & Gb). destruct s as [s|];[|cbn [lin3xy6_rows.knext];unfold lin3xv4_link.leanFront;rewrite D1;reflexivity].
   destruct (Fk (S z) Gb s (eq_sym Es)) as (E & F). destruct (kind_dec s Carry) as [C|C].
   { exfalso. rewrite C in F. destruct F as (_ & M4 & _). lia. }
   assert (Kn:knext k (S z) h (Old (Reg s))=kidF k (S z) h) by (cbn [lin3xy6_rows.knext];destruct s;try reflexivity;exfalso;exact (C eq_refl)). rewrite Kn. rewrite E in F,C. clear Es Kn E s.
   destruct (kindOf k (S z)) eqn:Ek.
   1,2,3:rewrite (lin3xw1_rows.kidF_old k (S z) _ ltac:(clear - Ub;lia) ltac:(rewrite Ek;tauto) ltac:(rewrite Ek;exact F)),(lin3xw1_rows.slot_two (rU k (S z)) 3 ltac:(clear - Ub;lia) D1),Ek.
   1,2:reflexivity.
   - destruct h;[reflexivity|exfalso;exact (Nh eq_refl)|reflexivity].
   - unfold lin3xw1_row.kidF. rewrite Ek,D1. reflexivity.
   - unfold lin3xw1_row.kidF. rewrite Ek. reflexivity.
   - exfalso. exact (C eq_refl). }
 rewrite (B _ A),(tie_reg k (S (S z)) D4). destruct (Fk _ Gc _ (tie_reg k (S (S z)) D4)) as (E & F). rewrite E in F. cbn [lin3xy6_rows.knext].
 rewrite (lin3xw1_rows.kidF_old k (S (S z)) F1 ltac:(lia) ltac:(rewrite <-E;tauto) F),(lin3xw1_rows.slot_two (rU k (S (S z))) 1 ltac:(lia) D2),<-E. reflexivity.
Qed.
End lin3xz3_rows.

Module lin3xz3_head.
(* Row two with a law of any kind under every root.
   part_lawF : under a root lin3ya4_seed0.RootAt, row two in a state lin3xz3_rows.GoodF (Law): its walk is the state's own LinkF.
   read_law, part_law_late : under the root that walks row two once more: the state's own RaiseF.   Both give lin3ya4_three3.HeadPart. *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state lin3xu0_arr lin3e223_place lin3xv6_kind
 lin3xv6_link lin3e35_kap lin3e27_geo lin3xx7_state lin3xv4_state.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation upperP := lin3e223_place.upperP.
Local Notation RootAt := lin3ya4_seed0.RootAt.
Local Notation GoodF := lin3xz3_rows.GoodF.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt
 lin3e671_law.rootDate.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Section Head.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation x := (horizonX k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 1<=z.
Let Z1 : 1<=z := Z2.
Lemma k7g : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma far2g : rU k 0+5<=rM k 0.
Proof. exact (lin3xy1_near.two_far k ltac:(clear -Kz Z2;lia)). Qed.
Section Any.
Variables (u mr lo:nat) (B:list run->list run) (f:lin3f27_link.front).
Hypothesis Ra : RootAt n0 u mr B f lo.
Section Law.
Variables (Sl:list run->list run) (f0:lin3f27_link.front).
Local Notation lawTwo := (lin3xx7_law.lawRow k 0 (rM k 0) Sl).
Theorem part_lawF : GoodF k 0 (Law Sl f0) -> lin3ya4_three3.HeadPart n0.
Proof.
 intros Gk hh cb (Sz & TD & Law & Stop). pose proof (proj1 (proj2 (proj1 Gk))) as Lf. destruct Gk as (_ & _ & _ & Lk & _). destruct Ra as (Ul & Sw & RL & Bot). pose proof k7g as K. pose proof far2g as Far.
 destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _). assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia). assert (Dp:dP (rD k 0)=Pnx P) by reflexivity. pose proof (lin3zg_head.final_low n0 z Kz) as (_ & F976). destruct (lin3zg_head.room_grow n0 Far) as (Gr & Gr2).
 exists (lin3zg_head.overT k u mr B lawTwo TD),22%Z,f0. split;[clear;lia|]. split.
 - exact (lin3zg_head.cross_two n _ (fun U=>lin3ya4_rear0.rearOf k u mr (B (lawTwo U))) TD (fun U c=>lin3xx7_state.two_law n0 Sl f0 U c K Lf) (fun U root=>RL _ root) Law).
 - apply lin3zg_head.head_none. refine (lin3zg_head.head_two n0 z Kz u mr lo lo (4*P+13) 0 (lin3f27_link.rowGrow (lin3xu0_row.rD k 0) (lin3xu0_row.rR k 0) (rU k 0) (rM k 0)) 0 _ lawTwo f 22 f0 TD hh cb Ul (proj1 Sz) (Stop _ _ Sw) Cq (fun U=>Bot (lawTwo U)) ltac:(unfold lin3f10_guard.rOK;lia) _ ltac:(clear;lia) ltac:(clear -Gr E2;lia)).
   intros U y e Y Yh H. destruct (lin3zg_head.room_first n0 z Kz y Far ltac:(clear -Yh;lia)) as (Rm & T4).
   destruct (Lk 21%Z f y y ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) ltac:(clear -Y E2 F976;lia) ltac:(rewrite Dp;change (Z.to_nat (21-536870912)) with 0;change (Pnx (Pnx P)) with (4*Pnx P+8);clear -Y T4;lia) ltac:(rewrite Dp;clear -Rm Gr2;lia) y e (conj (le_n _) (le_n _)) H)
    as (o & l & e' & y' & Run & M & W & D). exists o,l,e',y'. split;[exact Run|]. split;[exact M|]. split;[rewrite Nat.add_0_r;exact W|exact (D U)].
Qed.
End Law.
End Any.
Section LateRoot.
Variables (Sl:list run->list run) (f0:lin3f27_link.front).
Hypothesis M3 : C mod 4=3.
Hypothesis Hl : (15*(12*Z.of_nat P+16+4*lin3x05_guard.contact k)<=352*4^Z.of_nat P)%Z.
Theorem read_law : GoodF k 0 (Law Sl f0) -> lin3ya4_again1.ReadTwo n0 (lin3xx7_law.lawRow k 0 (S (rM k 0)) Sl) ((rM k 0-rU k 0)*(Pnx P+3)+x/2+(4*Pnx P+13)) f0.
Proof.
 intros (_ & _ & _ & _ & Rz). pose proof k7g as K. pose proof far2g as Far. assert (Dp:dP (rD k 0)=Pnx P) by reflexivity.
 intros U y e Y Yhi Fr. pose proof (lin3ya4_again1.room_two n0 z Kz Z1 M3 y (4*Pnx P+13) Yhi ltac:(lia)) as Rm. pose proof (Nat.mul_le_mono_r 5 (rM k 0-rU k 0) (Pnx P+3) ltac:(lia)) as T5.
 destruct (lin3zg_head.final_low n0 z Kz) as (_ & F976). assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia).
 destruct (Rz (lin3ya4_again1.raised_here n0 z Kz Z1 M3 Hl) 21%Z y e ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) ltac:(lia)
   ltac:(rewrite Dp;change (Z.to_nat (21-536870912)) with 0;change (Pnx (Pnx P)) with (4*Pnx P+8);clear -T5 Y;lia) ltac:(rewrite Dp;lia) Fr) as (o & l & e' & y' & Run & Mg & W1 & W2 & D).
 rewrite Dp in Mg,W1,W2. do 2 eexists. exists e',y'. split;[exact Run|]. split;[exact Mg|]. split;[change (rU k 0) with x in *;clear -W1 W2 T5 E2;lia|exact (D U)].
Qed.
Theorem part_law_late : GoodF k 0 (Law Sl f0) -> lin3ya4_three3.HeadPart n0.
Proof.
 intros Gk hh cb (Sz & TD & Law & Stop). pose proof k7g as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _). pose proof (proj1 (proj2 (proj1 Gk))) as Lf. pose proof far2g as Far.
 pose proof (read_law Gk) as Rt.
 do 3 eexists. split;[|split].
 2:{ intros U c Bt. destruct (lin3xx7_state.two_law n0 Sl f0 U c K Lf Bt) as (root & R1 & At).
     destruct (lin3ya4_again1.root_again n0 z Kz M3 Hl _ _ root (lin3xx7_state.law_again n0 Sl f0 U K Lf) At) as (edge & Go & Site).
     destruct (Law _ edge Site) as (dst & Run & End). exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 Go) Run)|exact End]. }
 2:{ exact (lin3zg_head.head_none _ _ _ _ _ _ _ (lin3ya4_again1.head_again n0 z Kz Z1 M3 Hl _ _ _ 0 TD hh cb (proj1 Sz) (Stop _ _ (lin3ya4_again1.sweep_here n0 z Kz M3 Hl)) Cq Rt
     ltac:(change (rM k 0) with (S (lin3e668_law.finalCall (rootDate k))) in *;change (rU k 0) with x in *;replace (S (lin3e668_law.finalCall (rootDate k))-x) with (S (lin3e668_law.finalCall (rootDate k)-x)) by lia;clear;unfold Pnx in *;lia))). }
 lia.
Qed.
End LateRoot.
End Head.
End lin3xz3_head.

Module lin3ya4_up2.
(* The child's row states as rows of lin3ya4_list0.
   GoodC k j st : a state lin3xz3_rows.GoodF (old, carrying, or a law with ChildF) and, for a law, its raised reading from FE and F1 (lin3ya4_law0.RaiseC).   good_old : lin3yb8_row.GoodW is GoodC.   conv1 : as a state of lin3xz1_state.
   RowC k j st  : what the list asks of a row: the entry's facts, ChildOK, one more visit and ChildUp when it is untied or pays at index >= 2, and a date 0 mod 4 if it carries.
   row_C   : GoodC -> RowC.   short_C : lin3ya4_list0.ShortState -> RowC (date + 1 = deadline).
   carry_C : k >= 8, a carrying row under any other: lin3ya4_list0.CarryC (lin3xz2_num: a tied row above pays; row three is never tied there).
   last_C  : the last front is F1 when the three top rows are of GoodC. cross_any : row two carrying, when row three takes the visit (Raises): from beforeTwo to the root. *)
Import lin3r_rules lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xx7_state lin3ya6_lcover
 lin3xv6_cover.
Local Notation rR := lin3xu0_row.rR.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation GoodF := lin3xz3_rows.GoodF.
Local Notation GoodW := lin3yb8_row.GoodW.
Local Notation ChildOK := lin3ya4_list0.ChildOK.
Local Notation ChildUp := lin3ya4_list0.ChildUp.
Local Notation cnext := lin3ya4_list0.cnext.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate
 lin3e729_caller.returnFields.
Definition GoodC k j (st:xstate) : Prop := GoodF k j st /\ match st with Law Sl f => lin3ya4_law0.RaiseC k j Sl f | _ => True end.
Definition RowC k j (st:lin3xz1_state.xstate) : Prop := lin3xz1_state.xFact k j st /\ ChildOK k j st /\
 (raisedOK k j -> rU k j<rM k j \/ (2<=j /\ rU k j=rM k j /\ (lin3e227_upper.tollL (dP (rD k j))<=lin3e570_row.rowPrice (rD k j) (rR k j) (rU k j))%Z) -> lin3xz1_pass.Raises k j st /\ ChildUp k j st) /\
 (lin3xz1_state.xCarry st=true -> rU k j mod 4=0).
Definition conv1 k i (st:xstate) : lin3xz1_state.xstate := match st with
 | Old (Reg Carry) => lin3xz1_state.Any true (fun b T=>rowsRuns [rowV k i b Carry] T) (fun _ _=>FE)
 | Old s => lin3xz1_state.Old s
 | Law Sl f => lin3xz1_state.Any false (fun b T=>lin3xx7_law.lawRow k i (lim k i b) Sl T) (fun _ _=>f) end.
Lemma conv1_carry k i st : lin3xz1_state.xCarry (conv1 k i st)=xCarry st.
Proof. destruct st as [[s|]|Sl f];[destruct s| |];reflexivity. Qed.
Lemma conv1_row k i b st T : lin3xz1_state.xrowB k i b (conv1 k i st) T=xrowB k i b st T.
Proof. destruct st as [[s|]|Sl f];[destruct s| |];reflexivity. Qed.
Lemma conv1_next k j b f st : cnext k j b f (conv1 k j st)=lin3xy6_rows.knext k j (if b then FE else f) st.
Proof. destruct st as [[s|]|Sl g];[destruct s| |];reflexivity. Qed.
Lemma good_old k j st : 7<=k -> j+4<=k -> GoodW k j st -> GoodC k j st.
Proof.
 intros K J G. split;[exact (lin3xz3_rows.good_W k j st K J G)|]. destruct st as [s|Sl f];[exact Logic.I|]. destruct G as [(G & Ev & Rd)|(_ & E)];[|discriminate E].
 intro Rs. exact (lin3ya4_up1.up_law k j K J Sl f Ev Rd Rs).
Qed.
Section Rows.
Variable n0 : nat.
Local Notation k := (level (S n0)).
Lemma conv1_fact j st : 7<=k -> j+5<=k -> GoodF k j st -> lin3xz1_state.xFact k j (conv1 k j st).
Proof.
 intros K J G. pose proof (lin3xz3_rows.conv_factF n0 j st K J G) as F.
 destruct st as [[s|]|Sl f];[destruct s| |];first [exact F|exact (lin3xz1_state.old_any _ _ _ _ _ F)].
Qed.
Lemma walked_of j st : lin3ya4_up1.UpLink k j (lin3xy6_rows.knext k j FE st) (xrowB k j true st) -> ChildUp k j (conv1 k j st).
Proof.
 intros U f Nf mg lo hi M1 L64 Lo Hi. rewrite conv1_next. destruct (U f mg lo hi Nf M1 L64 Lo ltac:(lia)) as (mg' & B & L). exists mg'. split;[exact B|].
 exact (lin3yb8_row.link_ext _ _ _ _ _ _ _ _ _ _ _ (fun T=>eq_sym (conv1_row k j true st T)) L).
Qed.
Theorem untied_up j st : 7<=k -> j+5<=k -> GoodC k j st -> raisedOK k j -> rU k j<rM k j -> ChildUp k j (conv1 k j st).
Proof.
 intros K J (G & Rl) Rs Un. apply walked_of. destruct (xCarry st) eqn:Ec.
 - pose proof (lin3xz3_rows.carry_F n0 j st G Ec) as W. rewrite (carry_is _ Ec). exact (lin3ya4_up1.up_wide k j K ltac:(lia) W Rs).
 - destruct st as [s|Sl f];[|exact (Rl Rs)].
   pose proof (lin3xz3_rows.calm_F k j _ G Ec) as (U13 & E & (_ & Gg & Fe & _)). destruct (leans_dec k j) as [L|L].
   + rewrite (kindE_lean k j L) in E,Fe. subst s. exact (lin3ya4_up1.up_lean k j K ltac:(lia) Fe Rs).
   + rewrite (kindE_reg k j L) in E. subst s. pose proof (Gg L) as Gd. pose proof Gd as (_ & F & _).
     destruct (kindOf k j) eqn:Kd;cbn [lin3xy6_rows.knext xrowB erowB].
     -- exact (lin3ya4_up1.up_paid k j K ltac:(lia) Gd Kd Rs).
     -- exfalso. unfold kindOf in Kd. repeat match type of Kd with context[if ?b then _ else _] => destruct b end;discriminate Kd.
     -- exfalso. cbn [Fact] in F. cbv zeta in F. lia.
     -- unfold lin3xw1_row.kidF. rewrite Kd. exact (lin3ya4_up1.up_odd k j K ltac:(lia) ltac:(lia) F Rs).
     -- unfold lin3xw1_row.kidF. rewrite Kd. exact (lin3ya4_up1.up_spent k j K ltac:(lia) F Rs).
     -- cbn [xCarry eCarry] in Ec. discriminate Ec.
Qed.
Theorem row_C j st : 7<=k -> j+5<=k -> GoodC k j st -> RowC k j (conv1 k j st).
Proof.
 intros K J GC. pose proof GC as (G & Rl). pose proof (conv1_fact j st K J G) as F. split;[exact F|]. split;[|split].
 - intros f mg lo hi M1 L64 Lo Hi. rewrite conv1_next.
   destruct (lin3xz3_rows.row_linkF n0 j false st mg f lo hi K ltac:(lia) G ltac:(discriminate) M1 L64 Lo ltac:(lia)) as (mg' & B & L). exists mg'. split;[exact B|].
   exact (lin3yb8_row.link_ext _ _ _ _ _ _ _ _ _ _ _ (fun T=>eq_sym (conv1_row k j false st T)) L).
 - intros Rs [Un|(J2 & Te & Pd)];[split;[intro T;exact (lin3xz1_state.raise_x k j _ T (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) Un F)|exact (untied_up j st K J GC Rs Un)]|].
   assert (E:st=Old (Reg Tie) /\ 13<=rU k j).
   { destruct (xCarry st) eqn:Ec;[exfalso;pose proof (lin3xz3_rows.carry_F n0 j st G Ec) as ((_ & Jm & _) & _);lia|].
     pose proof (lin3xz3_rows.calm_F k j st G Ec) as (U13 & Gx). split;[|exact U13]. destruct st as [s|Sl f];[|exfalso;pose proof (proj1 (proj1 Gx));lia].
     destruct Gx as (E & _). rewrite E. f_equal. exact (tie_reg k j Te). }
   destruct E as (-> & U13). split.
   + intro T. rewrite !conv1_row. apply (lin3xz2_row.tie_visit k j (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) J2 Te). rewrite <-Te. exact Pd.
   + apply walked_of. exact (lin3ya4_up1.up_tied k j K ltac:(lia) J2 Te U13 Pd Rs).
 - intro Ec. rewrite conv1_carry in Ec. exact (proj1 (proj2 (lin3xz3_rows.carry_F n0 j st G Ec))).
Qed.
Theorem short_C j : 7<=k -> j+5<=k -> S (rU k j)=rM k j -> lin3ya4_list0.ShortState k j -> exists st,RowC k j st.
Proof.
 intros K J Ed (st & F & Ok & Up & M4). exists st. split;[exact F|]. split;[exact Ok|]. split;[|exact M4].
 intros Rs _. split;[intro T;exact (lin3xz1_state.raise_x k j st T (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) ltac:(lia) F)|exact (Up Rs)].
Qed.
(* A carrying row under any other *)
Theorem carry_C j sts : 8<=k -> S j+5<=k -> RowC k j (sts j) -> lin3xz1_state.xCarry (sts j)=true -> RowC k (S j) (sts (S j)) -> lin3ya4_list0.CarryC k j sts.
Proof.
 intros K J (F & _ & _ & M4) Ec (_ & _ & Up & _). assert (K7:7<=k) by lia. specialize (M4 Ec). unfold lin3ya4_list0.CarryC. destruct (sts j) as [s|c Bd nx];[discriminate Ec|]. cbn [lin3xz1_state.xCarry] in Ec. subst c.
 destruct F as (Lt & _ & _ & _ & _ & Cy & _). destruct (Cy eq_refl) as (Rs & Nv).
 assert (Q:rU k (S j)<rM k (S j) \/ (2<=S j /\ rU k (S j)=rM k (S j) /\ (lin3e227_upper.tollL (dP (rD k (S j)))<=lin3e570_row.rowPrice (rD k (S j)) (rR k (S j)) (rU k (S j)))%Z)).
 { pose proof (lin3xw3_top.date_le k (S j) (PeanoNat.Nat.lt_le_incl _ _ K7)). destruct (Nat.eq_dec (rU k (S j)) (rM k (S j))) as [E|E];[right|left;lia].
   destruct j as [|j];[exfalso;pose proof (lin3xz2_num.three_free k K M4 Lt);lia|]. split;[lia|]. split;[exact E|]. exact (lin3xz2_num.tie_pays k (S j) (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(lia) M4 Lt E). }
 destruct (Up Rs Q) as (Rz & Cu). split;[exact Rz|]. intros b f. exact (Cu _ (Nv b f)).
Qed.
End Rows.
Lemma clast_app k sts : forall a j b len f,exists b1 f1,lin3ya4_list0.clast k sts j b (a+len) f=lin3ya4_list0.clast k sts (j+a) b1 len f1.
Proof.
 induction a as [|a IH];intros j b len f;[exists b,f;rewrite Nat.add_0_r;reflexivity|]. cbn [Nat.add lin3ya4_list0.clast]. destruct (IH (S j) (lin3xz1_state.xCarry (sts j)) len (cnext k j b f (sts j))) as (b1 & f1 & E).
 exists b1,f1. rewrite E. replace (S j+a) with (j+S a) by lia. reflexivity.
Qed.
Theorem last_C k z sts : k=z+7 -> 1<=z -> (forall i,z<=i<3+z -> exists st,GoodF k i st /\ sts i=conv1 k i st) -> (forall i,lin3xz1_state.xCarry (sts i)=true -> i<3+z -> S i<=z) -> topDates k ->
 forall b f,lin3ya4_list0.clast k sts 1 b (2+z) f=F1.
Proof.
 intros Kz Z1 G N Td b f. replace (2+z) with ((z-1)+3) by lia. destruct (clast_app k sts (z-1) 1 b 3 f) as (b1 & f1 & E). rewrite E. clear E. replace (1+(z-1)) with z by lia.
 destruct (G z ltac:(lia)) as (A & GA & EA). destruct (G (S z) ltac:(lia)) as (B & GB & EB). destruct (G (S (S z)) ltac:(lia)) as (D & GD & ED).
 assert (Ca:lin3xz1_state.xCarry (sts z)=false) by (destruct (lin3xz1_state.xCarry (sts z)) eqn:E;[pose proof (N z E ltac:(lia));lia|reflexivity]).
 assert (Cb:lin3xz1_state.xCarry (sts (S z))=false) by (destruct (lin3xz1_state.xCarry (sts (S z))) eqn:E;[pose proof (N (S z) E ltac:(lia));lia|reflexivity]).
 assert (Cd:lin3xz1_state.xCarry (sts (S (S z)))=false) by (destruct (lin3xz1_state.xCarry (sts (S (S z)))) eqn:E;[pose proof (N (S (S z)) E ltac:(lia));lia|reflexivity]).
 cbn [lin3ya4_list0.clast]. rewrite Ca,Cb. rewrite EA,EB,ED in *. rewrite conv1_carry in Ca,Cb,Cd. rewrite !conv1_next.
 pose (s7:=fun i=>if Nat.eqb i z then A else if Nat.eqb i (S z) then B else D).
 assert (Sa:s7 z=A) by (unfold s7;rewrite Nat.eqb_refl;reflexivity). assert (Sb:s7 (S z)=B) by (unfold s7;destruct (Nat.eqb_spec (S z) z);[lia|];rewrite Nat.eqb_refl;reflexivity).
 assert (Sd:s7 (S (S z))=D) by (unfold s7;destruct (Nat.eqb_spec (S (S z)) z);[lia|];destruct (Nat.eqb_spec (S (S z)) (S z));[lia|reflexivity]).
 pose proof (lin3xz3_rows.last_frontX k s7 z z (if b1 then FE else f1) Kz (le_n z)) as L. replace (3+z-z) with 3 in L by lia. cbn [lin3xy6_rows.klast] in L. rewrite Sa,Sb,Sd in L. apply L;[|exact Td].
 intros i I. assert (Q:i=z \/ i=S z \/ i=S (S z)) by lia. destruct Q as [->|[->| ->]];[rewrite Sa;exact (lin3xz3_rows.calm_F k _ _ GA Ca)|rewrite Sb;exact (lin3xz3_rows.calm_F k _ _ GB Cb)|rewrite Sd;exact (lin3xz3_rows.calm_F k _ _ GD Cd)].
Qed.
Theorem cross_any n0 st A c : let n:=S n0 in let k:=level n in 7<=k -> wideRow k 0 -> lin3xz1_pass.Raises k 1 st -> lin3e729_inner.beforeTwo n (lin3xz1_state.xrowB k 1 false st A) c ->
 exists dst,c -[tm]->+ dst /\ lin3xi2_seed.atRootB n (rowsRuns [rowV k 0 false Carry] (lin3xz1_state.xrowB k 1 true st A)) dst.
Proof.
 intros n k K Wd Rz (z0 & Start & Row). set (C:=lin3e671_law.rootDate k). pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 pose proof (proj1 (lin3e668_law.final_bounds k C (PeanoNat.Nat.lt_le_incl _ _ K) F)) as Jj. pose proof (lin3e653_start.computed_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as X.
 pose proof (lin3xy4_gate.visit_wide n 0 (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) Wd (lin3e786_clock.endClock n C c) (lin3xz1_state.xrowB k 1 false st A) (lin3xz1_state.xrowB k 1 true st A) z0 c) as Vis.
 pose proof (proj1 Wd) as (_ & _ & _ & _ & Tl & _). pose proof (Rz A) as Up. fold k in Vis.
 set (m:=lin3e668_law.finalCall C) in *. set (x:=lin3e653_start.horizonX k) in *.
 change (rU k 0) with x in Vis,Tl. change (rM k 0) with (S m) in Vis. change (rD k 0) with (lin3e437_six.secondD k) in Vis,Tl. change (rR k 0) with (lin3e554_source.initialUpper k) in Vis,Tl.
 assert (Begin:lin3e786_clock.endClock n C c (lin3xz1_state.xrowB k 1 false st A) x z0 c).
 { unfold lin3e786_clock.endClock. cbv zeta. fold m. rewrite (proj2 (Nat.leb_le _ _) Jj). split;[apply evstep_refl|exact Start]. }
 destruct (Vis (lin3e786_clock.end_flexible _ _ _) (lin3e786_clock.end_walking n C c (PeanoNat.Nat.lt_le_incl _ _ K) F) Up Begin Row) as (dst & _ & Out).
 unfold lin3e786_clock.endClock in Out. cbv zeta in Out. fold m in Out. rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. destruct Out as (Run & At).
 exists dst. split;[exact Run|]. split;[exact At|]. split;[|exact Logic.I].
 exact (eq_ind_r (fun T=>lin3e716_fields.secondRear k C T) (lin3e786_rear.low_rear k C _ (PeanoNat.Nat.lt_le_incl _ _ K) F Tl) (lin3ya4_wide0.law_carry k 0 Wd false _)).
Qed.
End lin3ya4_up2.

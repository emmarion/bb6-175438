From BusyCoq Require BB62 TM.
From L3 Require lin3ex1_levels lin3ya1_cond lin3ya7_rest lin3ya3_z_xs4_line lin3ya3_z_xs4_stop lin3ya3_lstop lin3h05_origin lin3e227_relay lin3ya1_open lin3ya8_z_xv1_cover lin3xv1_next.
From L3 Require lin3d27_death lin3d16_comp lin3e108_end lin3b1_jump lin3e787_stop lin3e35_kap lin3xv3_lwin lin3xw6_chain lin3xw6_cover lin3yb2_reg lin3yb2_kid lin3yb2_line lin3ya9_lnum lin3ya9_ltest lin3ya9_lline lin3xv3_cover lin3ya8_z_xu1_kid lin3ya5_cover lin3e699_guard lin3e699_pin lin3y03_kid lin3y03_num lin3e92_inv lin3e134_tok lin3e368_origin lin3v20_tail4 lin3e224_class lin3e308_test lin3e308_factor lin3e308_gate.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e83_law lin3h92_meter lin3xv1_cover lin3xv1_kid lin3xv1_kidm lin3xw5_cover lin3xw5_quad lin3xw5_use lin3ya9_lpass lin3ya9_lcover lin3ya9_cover.
(* lin3yb2_cover: THE STOP COVERS OF ALL FOUR ROUTES WITH THE GAP OF CROSSTWO CUT TO THE LEVELS WHOSE DEFICIT CHAIN DOES NOT LAND.  Rests on lin3xw6, lin3ya9; not on lin3xw6b.
   Integers of the level: A = 2^pK k, x = 1021 y, y = measured k (lastTurn k); on the line y = measuredL k (lastTurnL k).
   lowBand k w : 60 w < 13 A, 4091 A < 19208 w.   chainGap k w t : lowBand k w and chainF of the token t = None.
   GAP_two_chain (token twoT k; pinch, fold, child), LINE_two_chain (token lateL2 k).
   Pinch, fold: two_reg_or_chain, stop_cover_two (from lin3xw6_cover.stop_cover6_next), StopAt of the new base.
   Child: two_kid_or_chain, kid_cover_two (from lin3ya9_cover.kid_cover_chain); StopM: read it with a root.
   Line: line_two_or_chain, line_stop_cover6, line_kinds6, line_off_gaps6 (stepAt).
   head_two, head_four, head_twoL, head_fourL: the four head tokens as tokJ k i j with their sizes.
   chain_one : a window of one step makes chainF land.   Exact integers, no test, no number width, no level cap.  Not a statement that the machine never halts. *)
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation measured := lin3e699_pin.measured.
Local Notation PKK k := (lin3e35_kap.PK k).
Local Notation StopN := lin3ya8_z_xv1_cover.StopAt.
Definition lowBand (k:nat) (w:Z) : Prop := (60*w<13*2^pK k /\ 4091*2^pK k<19208*w)%Z.
Definition chainGap (k:nat) (w t:Z) : Prop := lowBand k w /\ lin3xw6_chain.chainF k (PKK k) (PKK k) (PKK k-1) (lin3xv3_lwin.dfOf k t)=None.
Definition twoT (k:nat) : Z := tokJ k (20+8*(lastTurn k+2)+2) (S (3+2*(lastTurn k+2))+2).
Definition GAP_two_chain (k:nat) : Prop := chainGap k (1021*measured k (lastTurn k)) (twoT k).
Definition LINE_two_chain (k:nat) : Prop := chainGap k (1021*measuredL k (lastTurnL k)) (lin3yb2_line.lateL2 k).
(* one step: the search of chainF finds a window (perhaps at a smaller depth, which serves as well) *)
Lemma findE_some k d L e : forall n s,s<=e<s+n -> (lin3d27_death.Kd (L-e)+lin3d16_comp.Tthr (L-e)<=d<=lin3e108_end.UKg (L-e))%Z -> exists r,lin3xw6_chain.findE k d L s n=Some r /\ r<=e.
Proof.
 induction n as [|n IH];intros s Se W;[exfalso;clear -Se;lia|]. cbn [lin3xw6_chain.findE].
 match goal with |- context [if ?b then _ else _] => destruct b eqn:B end;[exists s;split;[reflexivity|exact (proj1 Se)]|].
 destruct (Nat.eq_dec s e) as [->|Ne];[|exact (IH (S s) ltac:(clear -Se Ne;lia) W)].
 rewrite (proj2 (Z.leb_le _ _) (proj1 W)),(proj2 (Z.leb_le _ _) (proj2 W)) in B. discriminate.
Qed.
Theorem chain_one k f p L d e : lin3xw6_chain.chainW k p L d [e] -> lin3xw6_chain.chainF k (S f) p L d<>None.
Proof.
 cbn [lin3xw6_chain.chainW lin3xw6_chain.chainF]. intros (P2 & Le & Lp & W1 & W3 & W4 & W5).
 destruct (findE_some k d L e (L-lin3e35_kap.P0K k) 0 ltac:(clear -Lp;lia) W1) as (r & F & Re). rewrite F.
 destruct (lin3xw6_chain.findE_ok _ _ _ _ _ _ F) as (_ & _ & _ & Up).
 pose proof (lin3xw6_chain.p4_pos (lin3e35_kap.P0K k)) as P.
 set (d':=(4*d-12-6*Z.of_N (lin3b1_jump.LpN (p-1)))%Z) in *. clearbody d'.
 rewrite (proj2 (Nat.leb_le _ _) P2),(proj2 (Z.leb_le _ _) W4). rewrite (proj2 (Z.leb_le d' (lin3e108_end.UKg (L-r))) ltac:(clear -Up W4 W5 P;lia)). cbn [andb].
 rewrite (proj2 (Z.leb_le d' 0) ltac:(clear -W5 P;lia)),(proj2 (Z.leb_le _ _) W5). discriminate.
Qed.
Theorem nest_lands k e t : lin3xw6_chain.nestW k e [] t -> lin3xw6_chain.chainF k (PKK k) (PKK k) (PKK k-1) (lin3xv3_lwin.dfOf k t)<>None.
Proof. unfold lin3xw6_chain.nestW. replace (PKK k) with (S (2*lin3e35_kap.P0K k+1)) at 3 by (unfold lin3e35_kap.PK;clear;lia). exact (chain_one k _ _ _ _ e). Qed.
(* the four head tokens *)
Lemma head_two k : 7<=k -> exists i j,2<=j /\ lin3e92_inv.expOK i j /\ (4*j<=i+4 /\ i<=4*j) /\ Yq k i j=(1021*measured k (lastTurn k))%Z /\ tokJ k i j=twoT k.
Proof.
 intro K. destruct (lin3yb2_reg.two_meter k K) as (Ex & Y). do 2 eexists. split;[|split;[exact Ex|split;[|split;[|reflexivity]]]];[clear;lia|clear;lia|].
 rewrite <-Y. f_equal. clear. lia.
Qed.
Lemma head_four k : 7<=k -> exists i j,2<=j /\ lin3e92_inv.expOK i j /\ (4*j<=i+4 /\ i<=4*j) /\ Yq k i j=(1021*256*1021*measured k (lastTurn k))%Z /\ tokJ k i j=lin3xv3_cover.lateT k.
Proof.
 intro K. destruct (lin3ya9_ltest.head_six k K) as (Ex & Y). cbv zeta in Ex,Y. do 2 eexists. split;[|split;[exact Ex|split;[|split;[exact Y|reflexivity]]]];[clear;lia|]. unfold lin3e368_origin.firstIndex. cbn [lin3e368_origin.origin]. clear. lia.
Qed.
Section LineTok.
Variable N : nat.
Hypothesis K9 : 9<=level N.
Hypothesis K41 : level N mod 4=1.
Lemma head_twoL : exists i j,2<=j /\ lin3e92_inv.expOK i j /\ (4*j<=i+4 /\ i<=4*j) /\ Yq (level N) i j=(1021*measuredL (level N) (lastTurnL (level N)))%Z /\ tokJ (level N) i j=lin3yb2_line.lateL2 (level N).
Proof.
 destruct (lin3yb2_line.line_two_meter N K9 K41 (FD N K9)) as (Ex & Y). do 2 eexists. split;[|split;[exact Ex|split;[|split;[|reflexivity]]]];[clear;lia| |].
 - unfold lin3e227_relay.nextEight,lin3h05_origin.indexO,lin3e227_relay.twoExtra,lin3h05_origin.countO. cbn [lin3e368_origin.origin]. clear. lia.
 - rewrite <-Y. f_equal. clear. lia.
Qed.
Lemma head_fourL : exists i j,2<=j /\ lin3e92_inv.expOK i j /\ (4*j<=i+4 /\ i<=4*j) /\ Yq (level N) i j=(266864896*measuredL (level N) (lastTurnL (level N)))%Z /\ tokJ (level N) i j=lin3ya9_lline.lateL (level N).
Proof.
 pose proof (lin3ya9_lpass.line_six N K9 K41 (FD N K9)) as Y. pose proof (lin3v20_tail4.large_line true N _ (FD N K9)) as Lg. unfold lin3e224_class.largeExp in Lg.
 do 2 eexists. split;[|split;[|split;[|split;[|reflexivity]]]];[clear;lia|unfold lin3e92_inv.expOK;clear -Lg;lia| |].
 - unfold lin3e227_relay.nextEight,lin3h05_origin.indexO,lin3e227_relay.twoExtra,lin3h05_origin.countO. cbn [lin3e368_origin.origin]. clear. lia.
 - rewrite <-Y. f_equal. clear. lia.
Qed.
End LineTok.
Local Opaque lin3e699_guard.lastTurn lin3e699_pin.measured lin3e83_law.pK Yq lin3e35_kap.P0K lastTurnL measuredL.
Lemma low_two k : lowBand k (1021*measured k (lastTurn k)) -> lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossTwo.
Proof.
 intros (H1 & H2). pose proof (pow_pos k) as A0. unfold lin3e787_stop.chooseStop. cbv zeta. revert H1 H2 A0. generalize (measured k (lastTurn k)) (2^pK k)%Z. clear. intros y a H1 H2 A0.
 match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[reflexivity|lia] end.
Qed.
Lemma chain_dec k t (P:Prop) : (forall e0 es,lin3xw6_chain.nestW k e0 es t -> P) -> P \/ lin3xw6_chain.chainF k (PKK k) (PKK k) (PKK k-1) (lin3xv3_lwin.dfOf k t)=None.
Proof.
 intro H. destruct (lin3xw6_chain.chainF k (PKK k) (PKK k) (PKK k-1) (lin3xv3_lwin.dfOf k t)) as [es|] eqn:F;[left|right;reflexivity].
 destruct (lin3xw6_chain.chainF_cons _ _ _ _ _ _ F) as (e0 & es' & ->). exact (H e0 es' (lin3xw6_chain.chainF_ok _ _ _ _ _ _ F)).
Qed.
(* PINCH AND FOLD *)
Theorem two_reg_or_chain n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> lowBand k (1021*measured k (lastTurn k)) ->
 lin3ya3_z_xs4_stop.StopOK n z (S (lastTurn k)) \/ GAP_two_chain k.
Proof.
 intros n k Kz Z1 P64 Rt L. pose proof (low_two k L) as St.
 destruct (chain_dec k (twoT k) (lin3ya3_z_xs4_stop.StopOK n z (S (lastTurn k)))) as [H|H];[|left;exact H|right;exact (conj L H)].
 intros e0 es W. destruct Rt as [M|M];[exact (lin3yb2_reg.two_pinch n0 z e0 es Kz Z1 P64 St (proj1 L) W M)|exact (lin3yb2_reg.two_fold n0 z e0 es Kz Z1 P64 St (proj1 L) W M)].
Qed.
Lemma stop_at_new n z : StopAt n z -> StopN n z.
Proof. intros [H|(H1 & H2 & H)];[left;exact (lin3ya1_open.stop_new _ _ _ H)|right;exact (conj H1 (conj H2 (lin3ya1_open.stop_new _ _ _ H)))]. Qed.
Theorem stop_cover_two n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> (64<=pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 StopN n z \/ GAP_two_chain k \/ lin3xw6_cover.GAP_four_chain k \/ GAP_merge_four k \/ lin3xv1_next.NEXT_merge_four_odd n.
Proof.
 intros n k Kz Z1 P64 Rt. destruct (lin3xw6_cover.stop_cover6_next n0 z Kz Z1 P64 Rt) as [H|[H|H]];fold n in H;try (fold k in H);[left;exact (stop_at_new n z H)| |tauto].
 destruct (two_reg_or_chain n0 z Kz Z1 P64 Rt (proj1 H)) as [S|S];[left;left;exact S|tauto].
Qed.
(* THE CHILD *)
Theorem two_kid_or_chain n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> KID_two k ->
 lin3ya8_z_xu1_kid.StopM n (lin3y03_kid.hhOf lin3y03_num.Two (lastTurn k)) (lin3y03_kid.cbOf lin3y03_num.Two (PKK k)) \/ GAP_two_chain k.
Proof.
 intros k Kz K4 P64 L. pose proof (low_two k L) as St.
 destruct (chain_dec k (twoT k) (lin3ya8_z_xu1_kid.StopM n (lin3y03_kid.hhOf lin3y03_num.Two (lastTurn k)) (lin3y03_kid.cbOf lin3y03_num.Two (PKK k)))) as [H|H];[|left;exact H|right;exact (conj L H)].
 intros e0 es W. exact (lin3yb2_kid.two_kid n z e0 es Kz K4 W St (proj1 L) P64).
Qed.
Theorem kid_cover_two n z : let k:=level n in k=z+7 -> k mod 4=0 -> (64<=pK k)%Z ->
 (exists hh cb,lin3ya8_z_xu1_kid.StopM n hh cb) \/ GAP_two_chain k \/ lin3xw6_cover.GAP_four_chain k \/ (KID_merge_four k /\ lin3ya5_cover.quadLeft k) \/ KID_toll k.
Proof.
 intros k Kz K4 P64. destruct (kid_cover_chain n z Kz K4 P64) as [H|[H|H]];fold k in H;[tauto| |tauto].
 destruct (two_kid_or_chain n z Kz K4 P64 H) as [S|S];[left;do 2 eexists;exact S|tauto].
Qed.
(* THE LINE *)
Section Line.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Lemma two_specL : LINE_two k -> lin3e787_stop.stopSpec k (lin3e227_relay.nextEight (lin3h05_origin.indexO true (lastTurnL k)+8)) (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL k))))) lin3e787_stop.CrossTwo.
Proof.
 intros (H1 & H2). pose proof (YP N K9) as P. pose proof (lin3v20_tail4.large_line true N _ (FD N K9)) as Lg.
 set (i:=lin3e227_relay.nextEight (lin3h05_origin.indexO true (lastTurnL k)+8)) in *. set (t:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL k))))) in *.
 assert (Ei:i=17+8*(lastTurnL k+2)) by (unfold i,lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [lin3e368_origin.origin];clear;lia).
 assert (Et:t=2+2*(lastTurnL k+2)) by (unfold t,lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [lin3e368_origin.origin];clear;lia).
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as Vd.
 destruct (lin3e308_factor.four_amounts k i t ltac:(clear - K9;lia) Lg) as (B1 & _).
 assert (U:lin3e308_gate.amount k i t=measuredL k (lastTurnL k)) by (rewrite Ei,Et;exact (meter_formulaL k (lastTurnL k+2))).
 cbv beta iota zeta delta [lin3e787_stop.stopSpec].
 rewrite (lin3e787_stop.crossing_amount k i t) by (try (clear - K9;lia);apply Vd;clear;lia). rewrite (lin3e787_stop.crossing_amount k (i+2) (S t)) by (try (clear - K9;lia);apply Vd;clear;lia).
 rewrite B1,U. pose proof (pow_pos k) as A0. clear -H1 H2 P A0. generalize dependent (2^pK k)%Z. intros. lia.
Qed.
Theorem line_two_or_chain : LINE_two k -> lin3ya3_z_xs4_line.LinePass N \/ LINE_two_chain k.
Proof.
 intro L. destruct (chain_dec k (lin3yb2_line.lateL2 k) (lin3ya3_z_xs4_line.LinePass N)) as [H|H];[|left;exact H|right;exact (conj L H)].
 intros e0 es W. exact (lin3yb2_line.line_two N e0 es K9 K41 (FD N K9) (two_specL L) (proj1 L) W).
Qed.
Theorem line_stop_cover6 : LineGood N \/ LINE_two_chain k \/ LINE_four_chain k \/ LINE_quad k \/ LINE_lean k.
Proof. pose proof (line_stop_cover5 N K9 K41) as C. pose proof line_two_or_chain as F. unfold LineGood in *. tauto. Qed.
End Line.
Definition lineGap6 (k:nat) : Prop := LINE_two_chain k \/ LINE_four_chain k \/ LINE_quad k \/ LINE_lean k.
Theorem line_kinds6 N : 9<=level N -> level N mod 4=1 -> lin3ya3_lstop.LineStopAt N \/ LINE_two_chain (level N) \/ LINE_four_chain (level N) \/ LINE_quad (level N).
Proof.
 intros K9 K41. pose proof (line_stop_kinds5 N K9 K41) as C. pose proof (line_two_or_chain N K9 K41) as F.
 assert (Ps:lin3ya3_z_xs4_line.LinePass N -> lin3ya3_lstop.LineStopAt N) by (intro H;exists lin3ya3_lstop.KPass;exact H). tauto.
Qed.
Theorem line_off_gaps6 GT k : 9<=k -> k mod 4=1 -> lineRests GT k -> lin3ex1_levels.stepAt k \/ lineGap6 k \/ GT k.
Proof.
 intros K M (P & L & G). assert (E:level (k-4)=k) by (unfold level;lia).
 pose proof (line_stop_cover6 (k-4) ltac:(rewrite E;exact K) ltac:(rewrite E;exact M)) as C. rewrite E in C. unfold LineGood in C.
 assert (S:lin3ya7_rest.stepFrom (k-4) -> lin3ex1_levels.stepAt k) by (intro H;exact (lin3ya1_cond.line_stepAt k K M H)). unfold lineGap6. tauto.
Qed.

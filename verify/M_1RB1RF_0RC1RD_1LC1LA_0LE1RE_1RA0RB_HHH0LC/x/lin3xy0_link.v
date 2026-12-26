(* lin3xy0_link, by hand (stage lin3xy0): A ROW WALKED ONE DATE PAST ITS DEADLINE m WITH MARKER 0 GONE THERE, in the frame walkB of the ordinary and the leaning rows.
   tall_gone : a PAID row, no condition on the markers to spare.
   tall_gone_link : the same in the form linkAt (lists of ordinary rows; the line's rows are in that form).
   lean_gone : a LEANING row (lin3xv4_link.leanDate at its own deadline).
   Any row; both entry fronts FE and F1 (FV excluded: the extra turn starts on KE).  Pinch, fold (register StepM). *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya8_z_xt0_tall lin3xy0_read lin3xs6_z_v13_slot lin3e111_marg lin3v13_scan lin3xs6_z_v13_link lin3xs6_z_i44_link lin3ya8_z_xt2_read lin3e725_tag lin3f56_lean lin3e716_turn lin3h97_row lin3exv_edge lin3x92_cap lin3xf5_mark lin3e716_rear lin3e729_caller lin3xv4_visit lin3xv4_read lin3ya8_z_xv4_read lin3e766_roll lin3e594_prefix lin3e729_slots lin3w12_rowg lin3h78_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e227_upper lin3e570_row lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e766_roll lin3e93_sweep lin3f27_link lin3f27_fold lin3xs6_z_f10_guard lin3i42_link lin3xs6_z_i42_link lin3i03_meter lin3xv4_link lin3ya8_z_xv4_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker lin3e671_law.rootDate.
Local Notation AP := lin3e9_unit.AP.
Local Transparent rearAfter savedCount.
(* the count of the extra turn *)
Lemma saved_gone d r u h m a : u+S a=m -> wideMarker d r m=0 -> savedCount d r u h (S (S a))=0.
Proof. intros E W. cbn [savedCount]. rewrite E. exact W. Qed.
Theorem tall_gone_one d r u m a v mg fr lo hi : let P:=dP d in
 rOK mg -> rOK (mg+1) -> 976<=P -> lin3e725_tag.plainRow d r -> lin3h97_row.rowOK d r u -> lin3f56_lean.clearOK d r u -> lin3e716_turn.digitOK d r m -> u+S a=m ->
 lin3v13_scan.guardsV d r u (u/2) (S a) -> lin3e725_tag.pricesFit d r m (savedCount d r u (u/2) (S a)) -> 1<savedCount d r u (u/2) (S a) -> (0<=tollL P)%Z -> lin3exv_edge.spentMark d r m ->
 botOKG P (FE,3) v -> fr<>FV -> Z.to_nat (mg-536870912)+(Pnx P+36)<=lo -> hi+rowGrow d r u (S m)+4<=limit P ->
 forall q s,lo<=q<=hi -> stateG mg P (fr,3) q s -> exists obj len e q',StepM s obj len e /\ stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\ q<=q'+2 /\ q'<=q+rowGrow d r u (S m) /\ q+(S m-u)*(P+3)<=q'+2 /\
  forall T,den (rowRuns d r u (S m) v T) 0inf=obj (den T 0inf).
Proof.
 cbv zeta. intros R0 R1 Big Pl Ok Cl Dg Em Gd Pf C1 T0 Sp Bg Nf Lo Hi q s Q H.
 pose proof (lin3x92_cap.marker_gone d r m (proj1 Sp)) as W0. pose proof (saved_gone d r u (u/2) m a Em W0) as S0.
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 unfold rowGrow,rowRuns,afterPasses in *. replace (S m-u) with (S (S a)) in * by lia. rewrite S0 in *. 
 destruct (lin3xy0_read.gone_scan d r u (u/2) m a mg fr q s R0 Big Pl Ok Cl Dg Em Gd Pf C1 T0 Sp Nf ltac:(unfold Pnx in Lo;lia) ltac:(lia) H) as (o1 & l1 & e1 & y & Run1 & Ar & Ey & D1).
 assert (Bot:exists o l e q',StepM e1 o l e /\ stateG (mg+1) (Pnx (dP d)) (botG (FE,3) v) q' e /\ y<=q'+1 /\ q'<=y+3*dP d+9 /\ forall T,den (lin3e729_slots.slotRuns (dP d) v T) 0inf=o (den T 0inf)).
 { destruct Ar as [A|A].
   - exact (lin3xs6_z_i44_link.bottom_linkG mg (dP d) (FE,3) v y e1 R0 R1 ltac:(lia) Bg ltac:(lia) ltac:(lia) A).
   - exact (lin3xs6_z_v13_slot.bottom_linkV mg (dP d) v y e1 R0 R1 ltac:(lia) Bg ltac:(lia) ltac:(lia) A). }
 destruct Bot as (o & l & e & q' & Run & M & W1 & W2 & D). do 3 eexists. exists q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run)|]. split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
 intro T. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). cbn [trailRuns]. rewrite D1,D. reflexivity.
Qed.
Theorem tall_gone d r u m a v mg fr lo hi : let P:=dP d in
 rOK mg -> rOK (mg+1) -> 976<=P -> lin3e725_tag.plainRow d r -> lin3h97_row.rowOK d r u -> lin3f56_lean.clearOK d r u -> lin3e716_turn.digitOK d r m -> u+S a=m ->
 lin3v13_scan.guardsV d r u (u/2) (S a) -> lin3e725_tag.pricesFit d r m (savedCount d r u (u/2) (S a)) -> 1<savedCount d r u (u/2) (S a) -> (0<=tollL P)%Z -> lin3exv_edge.spentMark d r m ->
 botOKG P (FE,3) v -> fr<>FV -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r u (S m)+4<=limit P ->
 walkB mg P (fr,3) (botG (FE,3) v) lo hi (rowGrow d r u (S m)) 1 (rowRuns d r u (S m) v).
Proof.
 cbv zeta. intros R0 R1 Big Pl Ok Cl Dg Em Gd Pf C1 T0 Sp Bg Nf Lo Hi q s Q H.
 destruct (tall_gone_one d r u m a v mg fr lo hi R0 R1 Big Pl Ok Cl Dg Em Gd Pf C1 T0 Sp Bg Nf ltac:(lia) Hi q s ltac:(lia) H) as (o & l & e & q' & A & B & C & D & _ & F).
 exists o,l,e,q'. exact (conj A (conj B (conj C (conj D F)))).
Qed.
Theorem tall_gone_link d r u m a v mg fr f : let P:=dP d in
 rOK mg -> rOK (mg+1) -> 976<=P -> lin3e725_tag.plainRow d r -> lin3h97_row.rowOK d r u -> lin3f56_lean.clearOK d r u -> lin3e716_turn.digitOK d r m -> u+S a=m ->
 lin3v13_scan.guardsV d r u (u/2) (S a) -> lin3e725_tag.pricesFit d r m (savedCount d r u (u/2) (S a)) -> 1<savedCount d r u (u/2) (S a) -> (0<=tollL P)%Z -> lin3exv_edge.spentMark d r m ->
 botOKG P (FE,3) v -> botG (FE,3) v=f -> fr<>FV -> lin3ya8_z_xt0_tall.linkAt mg (d,r,u,S m,v) (fr,3) f.
Proof.
 cbv zeta. intros R0 R1 Big Pl Ok Cl Dg Em Gd Pf C1 T0 Sp Bg <- Nf fl lo hi ws Lo Hi Rest. refine (lin3ya8_z_xt0_tall.link_cons mg d r u (S m) v _ _ fl lo hi ws _ Rest). intros q s Q H.
 exact (tall_gone_one d r u m a v mg fr (lo+2*length ws) hi R0 R1 Big Pl Ok Cl Dg Em Gd Pf C1 T0 Sp Bg Nf ltac:(lia) Hi q s Q H).
Qed.
Section Lean.
Variables (d:ldat) (r:Z) (x m i:nat).
Hypothesis H : leanDate d r x m i.
Hypothesis Sp : lin3exv_edge.spentMark d r m.
Hypothesis Two : 1<wideMarker d r (m-1).
Hypothesis Dg : lin3e716_turn.digitOK d r m.
Local Notation P := (dP d).
Theorem lean_gone mg fr lo hi : rOK mg -> rOK (mg+1) -> fr<>FV -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r x (S m)+4<=limit P ->
 walkB mg P (fr,3) (leanFront x,3) lo hi (rowGrow d r x (S m)) 1 (lin3xv4_visit.leanRow d r x (S m)).
Proof.
 intros R0 R1 Nf Lo Hi q s Q St.
 pose proof H as (R & Pl & _ & Rd & Jm & X12 & _ & _ & Hb & _ & Last & _ & Cl). destruct (Rd ltac:(lia)) as (V & L & Rp & _ & Li & _).
 pose proof (proj1 (proj1 R)) as Big. pose proof (half_le x) as Hx. pose proof (slot_ok d r x m i H) as Sl. pose proof (layers d r x m i H) as Gd.
 pose proof (forms d r x m i H) as (_ & Ft & S1). assert (T0:(0<=tollL P)%Z) by lia.
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 assert (Ok:lin3h97_row.rowOK d r (S x)) by (split;[lia|exact (conj Li (conj Hp (conj Hm He)))]).
 pose proof (lin3x92_cap.marker_gone d r m (proj1 Sp)) as W0.
 assert (Et:exists a,m-S x=S a) by (exists (m-S x-1);lia). destruct Et as (a & Et). rewrite Et in Gd.
 assert (Sa:savedCount d r (S x) (x/2) (S a)=wideMarker d r (m-1)) by (cbn [savedCount];f_equal;lia).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. rewrite <-Sa in Tg.
 unfold rowGrow,lin3xv4_visit.leanRow,afterPasses in *. replace (S m-S x) with (S (S a)) by lia. replace (S m-x) with (S (S (S a))) in * by lia.
 rewrite (saved_gone d r (S x) (x/2) m a ltac:(lia) W0). rewrite (saved_gone d r x (x/2) m (S a) ltac:(lia) W0) in *. rewrite (Nat.mul_succ_l (S (S a))) in Hi|-*.
 destruct (lin3xy0_read.gone_scan d r (S x) (x/2) m a mg fr q s R0 Big Pl Ok Cl Dg ltac:(lia) Gd Tg ltac:(rewrite Sa;exact Two) T0 Sp Nf ltac:(unfold Pnx in Lo;lia) ltac:(lia) St) as (o1 & l1 & e1 & y & Run1 & Ar & Ey & D1).
 destruct (drop_nums d r x m i H) as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rs & Ff).
 destruct (lin3ya8_z_xv4_read.read_lean P _ (rowPrice d r x) G Big (low_band d r x m i H) Hb N3 N4 Gg mg sa sb y e1 R0 R1 Rs ltac:(lia) ltac:(lia) Ar) as (o2 & l2 & e & Run3 & M3 & D2).
 assert (Gr:lin3ya8_z_xv4_read.growL P sa sb<=4*P+11) by (unfold lin3ya8_z_xv4_read.growL;destruct sa,sb;lia).
 do 3 eexists. exists (y+lin3ya8_z_xv4_read.growL P sa sb).
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[rewrite <-Ff;exact M3|]. split;[lia|]. split;[lia|].
 intro T. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). etransitivity;[exact (D1 _)|]. rewrite D2. reflexivity.
Qed.
End Lean.

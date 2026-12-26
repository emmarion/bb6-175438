From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e720_land lin3e729_inner lin3e729_slots lin3e756_wide lin3e769_width lin3e774_inside lin3e785_join lin3e786_fields lin3e786_switch lin3e787_site lin3e93_sweep lin3ex4_pass lin3ex4_root lin3f27_fold lin3f27_link lin3f34_rows lin3f49_tail lin3h97_link lin3i03_meter lin3i08_join lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i42_low lin3i44_tape lin3i47_put lin3i48_level lin3i48_shape lin3i49_final lin3i49_form lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v05_step lin3v06_coarse lin3v06_grow lin3v08_fold lin3v10_fold lin3v11_rear lin3v11_tielevel lin3v13_link lin3v13_scan lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_root lin3v18_facew lin3v18_second lin3w03_size lin3w11_size lin3w12_guards lin3w12_rowg lin3w48_c_w12_level lin3w48_c_w17_rest lin3w48_c_w29_pinch lin3x47_face lin3x47_link lin3xb7_link lin3xi2_face lin3xi2_gone lin3xi2_link lin3xi2_num lin3xi2_rear lin3xi2_seed lin3xi2_shift lin3xi2_site lin3xi2_spent lin3xi2_visit lin3xs4_stop.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation lastPass := lin3v15_faceg.lastPass.
Local Notation secondLow := lin3v18_second.secondLow.
(* lin3xs4_product (gen_product.py, stage lin3xs4, question Q28): A REGULAR LEVEL STEP AS A PRODUCT OF ITS PARTS.
   stop:  StopOK n z mm             the stop leaves the root row at visit count mm (S q or S (S q)); any rear (lin3xs4_stop)
   root:  RootOK mm R               the root row R is walkable at every size, and ends with front rF R
   entry: EntryOK R ws              from the level's entry the stop's site is reached, its rear is the root row R over the rows ws
   rows:  RowsOK f ws               from front f, all the rows ws are walkable and end with front F1
   product_level: ANY four parts whose interface values (mm, R, ws, f) agree give the level step.  The level is a variable. *)
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation limit := lin3e714_train.limit.
Local Notation botG := lin3i42_link.botG.
Local Notation linkOK := lin3xb7_link.linkOK.
Local Notation atRoot := lin3e786_fields.atRoot.
Local Notation secondOut := lin3e786_switch.secondOut.
(* the root row: first date, first marker, payment under the row if any, bottom slot, front it ends with *)
Record rootD := mkRoot { rU:nat; rH:nat; rPay:option N; rSv:lin3e257_budget.fields; rF:lin3f27_link.front }.
Definition baseOf (P:nat) (R:rootD) (X:list run) : list run := match rPay R with None => lin3e729_slots.slotRuns P (rSv R) X | Some g => lin3x47_face.paidBase P g (rSv R) X end.
Definition growR d r mm (R:rootD) : nat := match rPay R with None => rowGrow d r (rU R) mm | Some _ => lin3x47_link.growP d r (rU R) (rH R) mm end.
(* the root row and then a link, in one step of the meter: lin3xb7_link.met_front_rowsK and lin3x47_link.met_front_rowsP together *)
Theorem met_root M m fr q d r mm R ws lo hi fl (X:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in let sc:=savedCount d r (rU R) (rH R) (mm-rU R) in
 dP d=P -> rU R<mm -> rH R<=rU R/2+1 -> fr<>FV -> botG (FE,3) (rSv R)=(rF R,3) ->
 (forall lo hi,Pnx P+39<=lo -> hi+rowGrow d r (rU R) mm+3<=limit P -> lin3v13_link.rowGuardV 9%Z d r (rU R) (rH R) mm (rSv R) (fr,3) lo hi) ->
 match rPay R with None => True | Some g => forall y,y<=limit P -> lin3e717_paid.endBounds P y g end ->
 Pnx P+39<=lo+2*length ws+1 -> hi+rowGrow d r (rU R) mm+P+6<=limit P ->
 linkOK 10%Z (Pnx P) (rF R,3) fl lo (hi+growR d r mm R) ws ->
 lo+2*length ws+1<=q<=hi ->
 lin3i03_meter.metAt M m (lin3h97_link.frontS 9 P fr (q+sc)) (den (rearAfter d r (rU R) (rH R) (mm-rU R) (baseOf P R (rowsRuns ws X)))) src ->
 exists dst q',src -[tm]->* dst /\ q'<=q+growR d r mm R+rowsGrow ws /\ q+(mm-rU R)*(P+3)<=q'+2*length ws+1 /\
  lin3i44_tape.atGM M m (10+Z.of_nat (length ws)) (lin3f27_fold.liftP (length ws) (Pnx P)) fl q' X dst.
Proof.
 destruct R as [u0 h pay sv f]. cbv beta iota delta [baseOf growR rU rH rPay rSv rF].
 intros P sc Ed Um Hh Nf Fr G EB Lo Hi Rest Q Fm.
 set (gr:=match pay with None => rowGrow d r u0 mm | Some _ => lin3x47_link.growP d r u0 h mm end) in *.
 set (Qe:=fun e:lin3e93_sweep.sst=>exists q2,q2<=q+gr+rowsGrow ws /\ q+(mm-u0)*(P+3)<=q2+2*length ws+1 /\
   lin3i42_link.stateG (10+Z.of_nat (length ws)) (lin3f27_fold.liftP (length ws) (Pnx P)) fl q2 e).
 match type of Fm with lin3i03_meter.metAt _ _ _ (den ?B) _ =>
  assert (St:forall s,lin3h97_link.frontS 9 P fr (q+sc) s -> exists ob len e,lin3i03_meter.StepM s ob len e /\ Qe e /\ den B 0inf=ob (den X 0inf)) end.
 { intros s F.
   assert (A:exists o1 l1 e1 q1,lin3i03_meter.StepM s o1 l1 e1 /\ lin3i42_link.stateG 10 (Pnx P) (f,3) q1 e1 /\ q<=q1+1 /\ q1<=q+gr /\ q+(mm-u0)*(P+3)<=q1+1 /\
     forall T,den (rearAfter d r u0 h (mm-u0) (match pay with None => lin3e729_slots.slotRuns P sv T | Some g => lin3x47_face.paidBase P g sv T end)) 0inf=o1 (den T 0inf)).
   { assert (F':lin3h97_link.frontS 9 (dP d) fr (q+sc) s) by (rewrite Ed;exact F). unfold gr in *. destruct pay as [g|].
     - destruct (lin3x47_link.row_afterP 9 d r u0 h mm sv g fr (lo+2*length ws+1) hi q s) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1);
        [rewrite Ed;apply G;[exact Lo|clear - Hi;clearbody P;revert Hi;generalize (rowGrow d r u0 mm) (limit P);intros;lia]|rewrite Ed;exact EB|exact Um|exact Hh|exact Q|exact Nf|exact F'|].
       exists o1,l1,e1,q1. rewrite Ed in M1,V1,D1. rewrite Fr in M1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|]. split;[exact W1'|]. split;[exact V1|exact D1].
     - destruct (lin3v13_link.row_afterV_lo 9 d r u0 h mm sv fr (lo+2*length ws+1) hi q s (G _ hi Lo ltac:(lia)) Um Hh Q Nf F') as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
       exists o1,l1,e1,q1. rewrite Ed in M1,V1,D1. rewrite Fr in M1. split;[exact Run1|]. split;[exact M1|]. split;[exact W1|]. split;[exact W1'|]. split;[exact V1|exact D1]. }
   destruct A as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
   destruct (Rest q1 e1 ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
   do 2 eexists. exists e2. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|]. split.
   - exists q2. split;[lia|]. split;[lia|exact M2].
   - cbv beta. rewrite D1,D2. reflexivity. }
 destruct (lin3i03_meter.met_step M m _ Qe _ (den X) src St Fm) as (dst & Run & (e & W & G0 & t & (q2 & B2 & B3 & Fe) & Rp & Ec & Mt)).
 exists dst,q2. split;[exact Run|]. split;[exact B2|]. split;[exact B3|].
 exists e,W,G0,t. exact (conj Fe (conj Rp (conj Ec Mt))).
Qed.
(* THE BAND of the top row's size: visit count mm = S q or S (S q), first date C or S C, row growth at most T/16 over the plain rows; dh is the visit count that the growth pays for *)
Theorem band n z qe u0 mm dh v gz q' :
 let k:=level n in let q:=lastTurn k in let T:=dP (profile k (S z)) in let P:=dP (lowD k 3) in
 k=z+7 -> rootDate k<=u0<=S (rootDate k) -> u0<mm -> S q<=mm<=S (S q) -> mm-u0<=dh -> dh+rootDate k<=S (S q) ->
 16*gz<=16*rowsGrow (lin3i48_shape.rowsOf k z)+T ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 qe+(mm-u0)*(P+3)<=q'+2*(3+z)+1 -> q'<=qe+(dh*(P+3)+u0+3*P+12)+gz -> 2*T<=q'<=16*T.
Proof.
 intros k q T P K U0 Cm Mm Dh Dq LG V1 V2 QL QH Lo Hi. subst k q T P.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 cbv zeta in R1,R2,R3,Cn,G.
 unfold lin3i48_shape.rootRow in G. cbn [lin3f27_fold.rowsGrow] in G.
 unfold lin3f27_link.rowGrow in G.
 destruct (lin3v05_band.top_facts (level n) z K) as (HF & HT & L1 & L2 & Hz & _ & _). cbv zeta in HF,HT,L1,L2.
 assert (N:n=z+3) by (unfold level in K;lia).
 destruct (lin3v05_front.cnt_closed (S n)) as [C1 C2].
 replace (S n+2) with (S (5+z)) in C1,C2 by lia. rewrite Nat.pow_succ_r' in C1,C2.
 assert (F5:1024<=4^(5+z)).
 { pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(lia) ltac:(lia)) as H5. change (4^5) with 1024 in H5. exact H5. }
 assert (TL:2*turnsLeft (S n) (18+4*lastTurn (level n)+2)+8*lastTurn (level n)+43>=cntA (S n) false /\
   2*turnsLeft (S n) (18+4*lastTurn (level n)+2)+8*lastTurn (level n)+41<=cntA (S n) false).
 { unfold lin3e705_end.turnsLeft,lin3e705_end.leftCount.
   revert Cn. generalize (cntA (S n) false),(lastTurn (level n)). intros c q Cn.
   destruct (Nat.even c);
    (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
       pose proof (Nat.mod_upper_bound w 2 ltac:(lia)) as E2;revert E1 E2;generalize (w/2),(w mod 2) end);
    intros a b E1 E2;split;lia. }
 unfold lin3v08_fold.uT in V1,V2.
 set (u:=turnsLeft (S n) (18+4*lastTurn (level n)+2)) in *. clearbody u.
 match type of G with ?a+_+_+_+_+_<=_ => set (sc2:=a) in *;clearbody sc2 end.
 change (dP (lowD (level n) 3)) with (Pnx (PK (level n))) in Lo,G,Hi.
 assert (EY:Pnx (PK (level n))+3+1=4*(PK (level n)+3)) by (unfold Pnx;lia).
 assert (EX:PK (level n)+3=2*P0K (level n)+5) by (unfold PK;lia).
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 assert (EN:Pnx (PK (level n))+3=4*PK (level n)+11) by (unfold Pnx;lia).
 pose proof (Nat.mul_le_mono_r _ _ (PK (level n)+3) F5) as FX.
 revert Lo Hi LG G QL QH R1 R2 R3 Cn C1 C2 TL EY EX EP EN HF HT L1 L2 Hz N K FX F5 V1 V2 Cm U0 Mm Dh Dq.
 generalize (4^(5+z)),(P0K (level n)),(PK (level n)+3),(Pnx (PK (level n))+3),(dP (profile (level n) (S z))),
  (rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),
  (lin3i42_low.rowsLowG (lin3i48_shape.rowsOf (level n) z)),
  (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf (level n) z)).
 generalize (Pnx (PK (level n))),(PK (level n)).
 intros pn pk F p0 X Y T C q c low grow. intros. clear low.
 set (d:=mm-u0) in *.
 assert (D:q+1<=d+u0<=q+2) by (unfold d;lia).
 assert (A1:2*F+2<=v+4*d) by lia.
 assert (A2:3*(v+4*dh)<=22*F) by lia.
 assert (B1:T+3<=F*X) by (rewrite EX;exact L2).
 assert (B2:F*X<=T+3*F).
 { rewrite EX. replace (2*p0+5) with ((2*p0+2)+3) by lia. rewrite Nat.mul_add_distr_l. lia. }
 pose proof (lin3v05_front.lin_lo v d X Y F T A1 B1 EY) as P1.
 pose proof (lin3v05_front.lin_hi v dh X Y F T A2 B2 EY) as P2.
 pose proof (Nat.mul_le_mono_r _ _ Y Dh) as P3.
 clearbody d. revert Lo Hi LG G QL QH P1 P2 P3 FX. generalize (v*X),(d*Y),(dh*Y),(S (S q)-C),(F*X),(1024*X). intros vX dY hY e FXp X1k. intros.
 pose proof (Nat.div_mod_eq C 2) as H1. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as H2.
 revert G Hi LG H1 H2. generalize (e*Y),(C/2),(C mod 2). intros eY ch cm. intros. unfold Pnx in *. lia.
Qed.
Section Product.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Local Notation T := (dP (profile k (S z))).
(* what the rows above the top row must allow: a head standing before the top row at any size in the band goes on to the next level's entry *)
Definition topOK (X:list run) : Prop := forall M q' b (e:Q*tape),2*T<=q'<=16*T -> lin3v14_face.capF n (S z) M -> c0 -[tm]->+ e ->
 lin3i44_tape.atGM M (S n) (13+Z.of_nat z) T (F1,b) q' X e -> exists dst,e -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Definition rearOf (R:rootD) (B:list run) : list run := rearAfter d r (rU R) (rH R) (S (q-rU R)) (baseOf P R B).
Definition EntryOK (R:rootD) (ws:list lin3f27_fold.rowD) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists c X,src -[tm]->+ c /\ topOK X /\ lin3xs4_stop.siteR n (rearOf R (rowsRuns ws X)) c.
Definition RootOK (mm:nat) (R:rootD) : Prop :=
 (C<=rU R<=S C /\ (rPay R<>None -> rU R=S C)) /\ rU R<q /\ rH R<=rU R/2+1 /\ botG (FE,3) (rSv R)=(rF R,3) /\
 match rPay R with None => True | Some g => forall y,y<=limit P -> lin3e717_paid.endBounds P y g end /\
 (forall fr lo hi,fr<>FV -> Pnx P+39<=lo -> hi+rowGrow d r (rU R) mm+3<=limit P -> lin3v13_link.rowGuardV 9%Z d r (rU R) (rH R) mm (rSv R) (fr,3) lo hi).
Definition RowsOK (f:lin3f27_link.front) (ws:list lin3f27_fold.rowD) : Prop :=
 length ws=3+z /\ 16*rowsGrow ws<=16*rowsGrow (lin3i48_shape.rowsOf k z)+T /\
 exists b,forall lo hi,T+39<=lo -> hi+2*rowsGrow ws+4<=limit (Pnx P) -> linkOK 10%Z (Pnx P) (f,3) (F1,b) lo hi ws.
Theorem product_level mm R ws :
 k=z+7 -> lin3xs4_stop.StopOK n z mm -> RootOK mm R -> EntryOK R ws -> RowsOK (rF R) ws ->
 forall src:Q*tape,c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros Kz (M & fr & qe & h & Lv & Sz) ((U0 & Up) & Uq & Hh & Fr & Pay & Gd) En (Len & Gz & b & Lk) src Start Nx.
 destruct (En src Start Nx) as (c & X & Run0 & Top & Site).
 destruct Sz as (Nf & Hh' & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 pose proof (lin3i08_join.root_scale k) as Ed.
 assert (Mm:S q<=mm<=S (S q)) by (destruct Lv as [(-> & _)|(-> & _)];lia).
 assert (At:exists mid,c -[tm]->+ mid /\ lin3i03_meter.metAt M (S n) (lin3h97_link.frontS 9 P fr (qe+savedCount d r (rU R) (rH R) (mm-rU R)))
   (den (rearAfter d r (rU R) (rH R) (mm-rU R) (baseOf P R (rowsRuns ws X)))) mid).
 { destruct Lv as [(-> & LP)|(-> & _ & LP)];destruct (LP _ c Site) as (mid & Run & At);exists mid;(split;[exact Run|]);unfold rearOf in At.
   - replace (S q-rU R) with (S (q-rU R)) by lia.
     replace (savedCount d r (rU R) (rH R) (S (q-rU R))) with (wideMarker d r q) by (unfold savedCount;replace (rU R+(q-rU R)) with q by lia;reflexivity). exact At.
   - match type of At with context[lin3e716_rear.putRear _ _ _ _ (rearAfter _ _ ?a ?m _ ?B)] => destruct (lin3i47_put.put_rear d r a m q B ltac:(lia)) as (Ew & Es) end.
     rewrite Es,<-Ew. exact At. }
 destruct At as (mid & Run1 & At).
 set (g:=growR d r mm R).
 assert (Bh:exists dh,mm-rU R<=dh /\ dh+C<=S (S q) /\ g<=dh*(dP d+3)+rU R+3*dP d+12 /\ rowGrow d r (rU R) mm+dP d+3<=dh*(dP d+3)+rU R+3*dP d+12+dP d+3).
 { assert (Gv:lin3v13_scan.guardsV d r (rU R) (rH R) (mm-rU R)).
   { destruct (lin3w11_size.stop_sizes n z qe h mm Kz Hh' Mm W1 W2) as (S1 & S3 & S4).
     pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf.
     destruct (Gd FE (Pnx P+39) 0 ltac:(discriminate) (le_n _)) as (_ & _ & _ & _ & Gv & _);[|exact Gv].
     assert (Gn:rowGrow d r (rU R) mm<=rowGrow d r C mm+1).
     { destruct (Nat.eq_dec (rU R) C) as [E|E];[rewrite E;lia|]. replace (rU R) with (S C) by lia. replace mm with (S (mm-1)) by lia. apply lin3w48_c_w29_pinch.grow_next. lia. }
     clear - S1 S4 Lu Gn. lia. }
   pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gv) as Sv.
   assert (Sv2:savedCount d r (rU R) (rU R/2) (mm-rU R)<=rU R/2+1).
   { destruct (mm-rU R) as [|a] eqn:E;[cbn [lin3e716_iter.savedCount];lia|]. change (savedCount d r (rU R) (rH R) (S a)<=rU R/2+1). lia. }
   pose proof (Nat.div_mod_eq (rU R) 2) as D1.
   unfold g,growR,lin3x47_link.growP,lin3f27_link.rowGrow. destruct (rPay R) as [y|] eqn:Ey.
   - exists (S (mm-rU R)). specialize (Up ltac:(discriminate)). rewrite (Nat.mul_succ_l (mm-rU R)). set (xx:=(mm-rU R)*(dP d+3)) in *. clearbody xx. split;[lia|]. split;[lia|]. split;[clear - Sv2 Hh D1;lia|clear - Sv2 Hh D1;lia].
   - exists (mm-rU R). set (xx:=(mm-rU R)*(dP d+3)) in *. clearbody xx. split;[lia|]. split;[lia|]. split;[clear - Sv2 Hh D1;lia|clear - Sv2 Hh D1;lia]. }
 destruct Bh as (dh & D1 & D2 & D3 & D4).
 pose proof (fun q' lo hi=>band n z qe (rU R) mm dh (turnsLeft (S n) h) (rowsGrow ws) q' Kz U0 ltac:(lia) Mm D1 D2 Gz V1 V2 Q1 Q2 lo hi) as Bd. cbv zeta in Bd.
 destruct (Bd (qe+(dh*(dP d+3)+rU R+3*dP d+12)+rowsGrow ws)) as (_ & Bh);[pose proof (Nat.mul_le_mono_r _ _ (dP d+3) D1);lia|apply le_n|].
 destruct (lin3w11_size.stop_sizes n z qe h mm Kz Hh' Mm W1 W2) as (S1 & S3 & S4).
 pose proof (lin3w03_size.limit_up k z Kz) as Lu. pose proof (lin3w03_size.root_floor k z) as Rf.
 pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;clear;lia)) as LM.
 rewrite Ed in *.
 assert (PT:P<=T) by (clear - Rf;unfold Pnx in *;lia).
 destruct (met_root M (S n) fr qe d r mm R ws (qe-(2*(3+z)+1)) qe (F1,b) X mid) as (e & q' & Run2 & Hi & Lo & End).
 - exact Ed.
 - lia.
 - exact Hh.
 - exact Nf.
 - exact Fr.
 - intros lo hi L H. exact (Gd fr lo hi Nf L H).
 - exact Pay.
 - change (upperP (S (S n)+2)) with P. rewrite Len. clear - S1 Rf. lia.
 - change (upperP (S (S n)+2)) with P. clear - Bh D4 Lu PT S1. lia.
 - change (upperP (S (S n)+2)) with P. apply Lk;[clear - S1;lia|]. fold g. clear - Bh D3 Lu LM S1. lia.
 - rewrite Len. clear - S1. lia.
 - exact At.
 - change (upperP (S (S n)+2)) with P in Lo,End. fold g in Hi. rewrite Len in Lo,End. rewrite lin3i48_shape.scale_top in End. replace (10+Z.of_nat (3+z))%Z with (13+Z.of_nat z)%Z in End by (clear;lia).
   pose proof (Bd q' Lo ltac:(clear - Hi D3;lia)) as Q.
   pose proof (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run0 Run1) Run2) as Run.
   destruct (Top M q' b e Q Cap (progress_trans _ _ _ _ Start Run) End) as (dst & Go & N).
   exists dst. split;[exact (progress_trans _ _ _ _ Run Go)|exact N].
Qed.
End Product.

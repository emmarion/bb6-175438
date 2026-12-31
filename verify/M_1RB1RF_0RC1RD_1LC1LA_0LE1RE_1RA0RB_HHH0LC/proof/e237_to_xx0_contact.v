(* 25 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e112_to_e216_room e206_to_e482_bill e221_to_e308_gate e772_bounds_to_bounds
 full_merge e225_to_e226_exit e27_to_e38_up e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow e40_to_e273_merge
 e83_to_e105_model e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e16_child lin3e16_lives lin3e309_rate lin3e309_normalize.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e257_budget.
Local Open Scope nat_scope. Local Open Scope Z_scope.
(* The slot of a row: its last gap, a fee and a saved word. *)
Definition slot := (N*option N*option N)%type.
Definition phaseR (v:slot) : nat :=
 (match v with
 | (_,None,None)=>0 | (_,Some _,None)=>1
 | (_,None,Some _)=>2 | (_,Some _,Some _)=>3 end)%nat.
End lin3e257_budget.

Module lin3e276_value.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e16_child lin3e20_zone lin3e27_merge lin3e237_value lin3e257_div.
Local Open Scope Z_scope.
Lemma child_account P x g rho m c s inc e :
 let q:=S (Pnx P) in
 (c<=g)%N -> costData P x rho m c -> Child (pc3 P) rho (g-c) s inc e ->
 15*(psi (FO q tE) s+Z.of_N e)=price3 P x g+60 /\
 Z.of_N (6+3*s+(inc+m))=token P x g.
Proof.
 intros q H (O & M) (_ & _ & _ & V & I).
 assert (A:PEof P=S (pc3 P)) by (unfold PEof,pc3;lia).
 replace (2*pc3 P+3)%nat with q in V,I by (unfold q,pc3,Pnx;lia).
 rewrite <-A in V,I. rewrite N2Z.inj_sub in V,I by lia.
 assert (V':15*(psi (FO q tE) s+Z.of_N e)=price3 P x g+60).
 { unfold price3,lin3e27_law.CD. replace (128*4^Z.of_nat P*x+PEc (S P) (KR P)) with (psi (FE (PEof P) tE) rho+Z.of_N c-4) by lia. rewrite V. unfold pc3. ring. }
 split;[exact V'|].
 pose proof (psiE_cells (PEof P) rho) as Y. pose proof (psiO_cells q s) as Z0.
 pose proof (proj1 (exact_fees P x g)) as B.
 unfold yield3 in B. lia.
Qed.
End lin3e276_value.

Module lin3e276_enter.
Import lin3e237_value lin3e257_div lin3t_round lin3b1_jump lin3r13_psi lin3e20_zone.
Local Open Scope Z_scope.
(* The child u has settled in e blanks: they lower its value and the gap behind it alike, and the token does not see them. *)
Definition measured_child P x g u m e :=
 (u<=2*LpN (S (Pnx P)))%N /\ Z.of_N e<=4*Z.of_nat (S (Pnx P))+4 /\
 15*(psi (FO (S (Pnx P)) tE) u+Z.of_N e)=price3 P x g+60 /\
 Z.of_N (6+3*u+m)=token P x g.
Local Opaque token price3.
End lin3e276_enter.

Module lin3e274_return.
Import lin3e229_hit lin3e232_psi lin3e237_value lin3e39_sz lin3e42_fast lin3e16_child lin3e20_zone lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope.
Lemma price_floor P x g : RegA P ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 15*p4 (S (Pnx P))<=2*price3 P x g.
Proof.
 intros ((J & _) & _) L. unfold hitValue in L.
 exact (psi_lower P _ ltac:(lia) ltac:(rewrite p4_eq;exact L)).
Qed.
Lemma yield_floor P x g : RegA P -> 0<=x ->
 price3 P x g<=yield3 P x g.
Proof.
 intros (R & _ & R') H. unfold yield3.
 pose proof (OGPE_R P R) as T.
 assert (U:0<FF (pc3 P)) by (unfold FF;apply Z.pow_pos_nonneg;lia).
 rewrite Z.mul_add_distr_r,Z.mul_1_l. lia.
Qed.
Lemma next_scale P :
 4096*(p4 P*p4 P)<=p4 (S (Pnx P)).
Proof.
 assert (L:(P+P+6<=S (Pnx P))%nat) by (unfold Pnx;lia).
 pose proof (compare_p4 _ _ L) as V. rewrite !p4plus in V.
 change (p4 6) with 4096 in V. lia.
Qed.
End lin3e274_return.

Module lin3e288_reserve.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e27_merge lin3e257_div lin3e229_hit lin3e230_cost lin3e227_upper lin3e34_tr
 lin3e274_return lin3e42_fast lin3e216_room lin3e20_zone lin3m2_ahalf lin3e230_tight lin3e9_inv lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition rich P (G:N) := 4096*(p4 P*p4 P)<=Z.of_N G.
Lemma rich_return P x g :
 RegA P -> 0<=x ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 rich P (Z.to_N (token P x g)-2)%N.
Proof.
 intros R H U.
 pose proof (price_floor _ _ _ R U) as T.
 pose proof (yield_floor P x g R H) as V.
 pose proof (proj1 (exact_fees P x g)) as W.
 pose proof (compare_p4 (P+P+7) (S (Pnx P)) ltac:(unfold Pnx;lia)) as D.
 rewrite !p4plus in D. change (p4 7) with 16384 in D.
 assert (0<=p4 P*p4 P) by nia. unfold rich. lia.
Qed.
Definition hold P G a := Z.to_N (gz G+4*a-KR P-tollL P).
Definition word P g x :=
 let q:=(2*S P+2)%nat in
 Z.to_N (Z.of_N g-4-(128*4^Z.of_nat P*x+PEc (S P) (KR P)-psi (FE q tE) 0)-Z.of_nat (cOv q)).
Definition save P G a b := word P (hold P G a) b.
Lemma word_form P g x : word P g x=Z.to_N (Z.of_N g-4-MRof P x).
Proof. unfold word,MRof. cbv zeta. f_equal. ring. Qed.
Lemma save_form P G a b :
 save P G a b=Z.to_N (Z.of_N (hold P G a)-4-MRof P b).
Proof. exact (word_form P (hold P G a) b). Qed.
Lemma rich_gap P G a b :
 RegA P -> rich P G -> 0<=a -> 4*b<=4^Z.of_nat P ->
 childRoom P (save P G a b).
Proof.
 intros D H A U.
 pose proof (cost_child P D) as C.
 pose proof (cost_merge _ _ D U) as M.
 unfold rich in H. rewrite save_form. unfold childRoom,thirdGap,hold,gz,Pnx.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) end.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 pose proof (lin3e38_sz.n_A _ (proj1 D)) as N0. pose proof (lin3e38_sz.A_big _ (proj1 D)) as A0. rewrite <-p4_eq in N0,A0.
 assert (1000000*p4 P<=p4 P*p4 P) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
End lin3e288_reserve.

Module lin3e288_class.
Import lin3e41_tow.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma max_width d : LvD d -> 4*dM d<=4^Z.of_nat (dP d).
Proof.
 intros (_ & _ & _ & _ & T). lia.
Qed.
End lin3e288_class.

Module lin3e299_loose.
Import lin3e38_sz lin3e20_zone lin3e227_upper lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition loose P u : lev :=
 ([(6*lin3b1_jump.LpN P)%N],Some (Z.to_N (u-tollL P)),None).
Lemma toll_room P : RegSz P -> tollL P+4100<=8*p4 (S P).
Proof.
 intro R. rewrite UK_R by exact R.
 change (S P) with (1+P)%nat. rewrite p4plus. change (p4 1) with 4.
 rewrite p4_eq. pose proof (L_A _ R). pose proof (A_big _ R). lia.
Qed.
End lin3e299_loose.

Module lin3e259_origin.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e27_merge lin3e41_tow lin3e227_upper lin3e237_value lin3e27_law lin3e16_child lin3e39_link.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition income d :=
 let P:=dP d in
 EXG (dlam d) (dkap d) (KR P) (tollL P) (128*4^Z.of_nat P)
    (OGc (S P) (KR P)) (PEc (S P) (KR P))
    (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)).
Local Opaque KR OGc PEc CD FF.
Definition linkPhi d :=
 let P:=dP d in let q:=(2*S P+2)%nat in
 phiG (dlam d) (dkap d) (KR P) (tollL P) (128*4^Z.of_nat P)
   (OGc (S P) (KR P)) (PEc (S P) (KR P))
   (psi (FE q tE) 0) (Z.of_nat (lin3m2_ahalf.cOv q))
   (CD P) (FF (pc3 P)) (phi3 P 0) (final3 P)
   (Z.of_nat (debc (pc3 P))+U16' P).
End lin3e259_origin.

Module lin3e302_pure.
Import lin3e27_geo lin3e39_link lin3e302_slope.
Local Open Scope Z_scope.
Definition multiplier l A F := spread l*slope l A F.
Local Opaque lamNext EXG phiG tauG kapN slope spread.
Lemma link_pure l k K U A O E Z0 C D F p J V B Lf x G u :
 let X:=EXG l k K U A O E D F p in let Y:=phiG l k K U A O E Z0 C D F J V B in
 let N:=kapN l k K U O E Z0 C p J V B Lf in
 F=3*Lf+1 ->
 Sh0G l k K U A O E D F p x G -> 15*u=15*G+Y x ->
 lamNext l*vL (lamNext l) N u=multiplier l A F*vL l k x.
Proof.
 intros X Y N T S0 R.
 pose proof (hkapG l k K U A O E Z0 C D F p J V B Lf T) as H.
 unfold Y in R. rewrite phiG_aff in R.
 pose proof (cancel (lamNext l) (tauG l k) G u x (X 0) (X 1-X 0) (Y 0) (Y 1-Y 0) N
    (slope l A F) S0 R H (difference l k K U A O E Z0 C D F p J V B)) as W.
 rewrite shift_const in W. rewrite W. unfold multiplier. ring.
Qed.
Definition factor P l :=
 multiplier l (128*4^Z.of_nat P) (4^Z.of_nat (2*P+5)).
End lin3e302_pure.

Module lin3e237_budget.
(* The budget of a row, for any factor l, offset k and size P: what it is, by what factor the next row's mass is larger, and its range. *)
Import lin3e16_child lin3e39_sz lin3e42_fast lin3e237_value.
Local Open Scope Z_scope.
Lemma third_ff P : FF (pc3 P)=1024*(4^Z.of_nat P*4^Z.of_nat P).
Proof.
 unfold FF,pc3. replace (Z.of_nat (2*P+3+2)) with (5+(Z.of_nat P+Z.of_nat P)) by lia.
 rewrite !Z.pow_add_r by lia. reflexivity.
Qed.
Lemma row_const P : RegA P -> 4+CONL P=18*Z.of_nat P+17-64*4^Z.of_nat P.
Proof.
 intros (R & S0a & T). rewrite (CON_R P R S0a T). lia.
Qed.
End lin3e237_budget.

Module lin3e277_balance.
Import lin3e237_value lin3e257_div lin3e9_unit lin3e16_turn lin3e20_zone lin3e276_enter.
Local Open Scope Z_scope.
Lemma measured_bill P x g s m e :
 measured_child P x g s m e ->
 Z.of_N (bOf (S (Pnx P)) s)+Z.of_N e=bill P x g/15+4.
Proof.
 intros (H & _ & E & _).
 rewrite (bOf_psi _ _ H).
 pose proof (proj2 (exact_fees P x g)) as T.
 unfold bill,phi3,final3 in T |- *.
 assert (Q:odd3 P=S (Pnx P)) by (unfold Pnx,odd3,pc3;lia).
 rewrite Q in T |- *. lia.
Qed.
End lin3e277_balance.

Module lin3e577_tick.
Import lin3e30_carry.
Local Open Scope Z_scope.
Definition goesUp P r z w := forall X, AscV P X r z (Z.to_N X) w.
End lin3e577_tick.

Module lin3e525_tick.
Export lin3e577_tick.
Import lin3e9_inv lin3b1_jump lin3e40_cross lin3e30_carry lin3e34_tr lin3e525_pass lin3e41_tow lin3e257_div lin3e257_budget lin3e271_full lin3e288_reserve
 lin3e227_upper lin3e230_cost.
Local Open Scope Z_scope.
Definition lastPaid P r rs := last (newL P r rs) 0.
Definition budgeted d r rs :=
 LvD d /\
 tested (dP d) (dlo d) (dM d) r rs.
Definition sixGap P := (6*lin3b1_jump.LpN P)%N.
Definition readyGap d s := lin3e34_tr.GI (dP d) (dM d) s.
Definition further P x g gf := thirdGap P gf-bill P x g/15.
Lemma rise_top P r :
 (1<=P)%nat -> 0<=r-tollL P ->
 goesUp P r [] [([sixGap P],Some (Z.to_N (r-tollL P)),None)].
Proof. intros H U X. exact (ascV_nil P X r H U). Qed.
Import lin3e9_unit lin3e11_inv lin3e20_asc lin3e20_zone lin3e27_merge lin3e276_trail.
(* A visit asks one thing of the prices of a row, paid or not: each lies
   between the floor lo and AP, and lands. The size P is any regular one,
   not only that of an entry of the table. *)
Definition shortScan P lo r rs := lin3e38_sz.RegSz P /\ 0<=lo /\ tested P lo (AP P) r rs.
Lemma paid_short d r rs : budgeted d r rs -> shortScan (dP d) (dlo d) r rs.
Proof.
 intros (((Reg & _) & _ & Lo & _ & Cap) & B & T).
 pose proof (proj1 (lin3e40_lvg.wide_bounds _ Reg)). pose proof (Z.pow_nonneg 4 (Z.of_nat (dP d))).
 split;[exact Reg|]. split;[exact Lo|]. split;[eapply Forall_impl;[|exact B]|eapply Forall_impl;[|exact T]];intros x X;cbv beta in *;intuition lia.
Qed.
Lemma short_floor P lo r rs : shortScan P lo r rs -> 0<=lastPaid P r rs.
Proof. intros (_ & Lo & T). exact (Z.le_trans _ _ _ Lo (proj1 (tested_last T))). Qed.
Lemma cross_short P lo r rs s n G :
 let x:=lastPaid P r rs in
 shortScan P lo r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b Ge,
 Crosses P s n G (gapsOf P rs++[sixGap P]) Bs a b Ge /\ contactData P x Ge a b /\ left_labels P rs r s n Bs.
Proof.
 intros x (Reg & _ & Paid) S0 R. pose proof (proj1 Reg) as HP.
 destruct (tested_cross P _ _ _ _ (sixGap P) Reg (Z.le_refl _) Paid (lin3e40_lvg.six_long P ltac:(lia))) as (V & Q & X & _).
 change (last (newL P r rs) 0) with x in X. rewrite <-R in V.
 destruct (crossU_last P (gapsOf P rs) _ s n G ltac:(lia) S0 V) as (Bs & a & b & Ge & HX & CD & EBl).
 cbv zeta in CD,EBl. rewrite R in CD,EBl. rewrite Q in EBl. rewrite X in CD. unfold sixGap in CD.
 exists Bs,a,b,Ge. exact (conj HX (conj CD EBl)).
Qed.
(* Up to 15 A = 352 X the last price merges with the whole train. *)
Lemma cross_merge P lo r rs s n G :
 let x:=lastPaid P r rs in
 shortScan P lo r rs -> 15*lin3e772_index.chargeAt P x<=352*4^Z.of_nat P ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b h rho m c,
 Crosses P s n G (gapsOf P rs++[sixGap P]) Bs a b h /\
 merges P a b h rho m c /\ left_labels P rs r s n Bs /\ costData P x rho m c.
Proof.
 intros x Scan Band S0 R.
 destruct (cross_short P lo r rs s n G Scan S0 R) as (Bs & a & b & h & X & C & Labels).
 destruct (full_merge.full_merge P x h a b (proj1 Scan) C Band) as (rho & m & c & M & Cost).
 exists Bs,a,b,h. exists rho,m,c. exact (conj X (conj M (conj Labels Cost))).
Qed.
(* The room a slot needs for a visit at the price x. *)
Definition slotRoom P x G (a b:option N) :=
 match a with
 | None=>KR P+tollL P+4<=Z.of_N G
 | Some g=>b=None /\ G=sixGap P /\ 15*lin3e772_index.chargeAt P x<=352*4^Z.of_nat P /\ MRof P x<=Z.of_N g-4
 end.
Definition returnGap P x g := (Z.to_N (token P x g)-2)%N.
(* The slot after any visit, from the price x alone. A bare gap is crossed and
   holds a fee. A fee without a word is merged into a word. A fee
   with a word pays for the call above, and one gap comes back. *)
Definition nextSlot P x (v:slot) : slot :=
 let '(G,a,b):=v in
 match a,b with
 | None,_=>(sixGap P,Some (hold P G x),b)
 | Some g,None=>(middleFee P x,None,Some (word P g x))
 | Some g,Some _=>(returnGap P x g,None,None)
 end.
(* A bare gap takes one more marker; a fee gives one up. *)
Definition nextList P r rs (a:option N) :=
 match a with None=>newL P r rs | Some _=>removelast (newL P r rs) end.
Definition visitSlot P r rs G (a b:option N) : lst :=
 let '(H,c,e):=nextSlot P (lastPaid P r rs) (G,a,b) in (nextList P r rs a,H,c,e).
Theorem row_step P lo r rs G a b z :
 shortScan P lo r rs -> slotRoom P (lastPaid P r rs) G a b ->
 goesUp P r (lvOf P (rs,G,a,b)::z) (lvOf P (visitSlot P r rs G a b)::z).
Proof.
 intros Scan Room X. pose proof (short_floor _ _ _ _ Scan) as X0. pose proof (proj1 Scan) as Reg. pose proof (proj1 Reg) as HP.
 destruct a as [g|];cbn [slotRoom] in *.
 - destruct Room as (-> & -> & Band & Room). intros s n Y S0 EX EG.
   destruct (cross_merge P lo r rs s n Y Scan Band S0 ltac:(lia)) as (Bs & a & b & h & rho & m & c & Path & Merge & Labels & Cost).
   unfold left_labels in Labels. rewrite EX in Labels.
   exact (row_merge P s n Y X (lastPaid P r rs) _ _ g z _ _ _ _ _ _ _ ltac:(lia) Path Merge ltac:(unfold MRof in Room;lia) Cost Labels).
 - destruct (lin3e38_lvk.costs_R P Reg) as (_ & U & _). change (0<=tollL P) in U.
   destruct (lin3e40_lvg.wide_bounds P Reg) as (Top & _ & Min). pose proof (Z.pow_nonneg 4 (Z.of_nat P)).
   destruct (tested_cross P _ _ r rs G Reg (Z.le_refl _) (proj2 (proj2 Scan)) ltac:(lia)) as (C & _ & _ & _ & L & E).
   pose proof (ascV_placeG P X r (gapsOf P rs++[G]) b z ltac:(lia) C) as A. cbv zeta in A.
   rewrite L,E,<-(KR_KU P ltac:(lia)) in A. change (last (newL P r rs) 0) with (lastPaid P r rs) in A.

   assert (Rest:0<=gz G+4*lastPaid P r rs-KR P-tollL P) by (unfold gz;lia).
   exact (A ltac:(lia) Rest).
Qed.
(* A paid row has the room at every date, whatever its next price. *)
Lemma paid_room d r rs G a b :
 let P:=dP d in budgeted d r rs -> readyGap d (rs,G,a,b) -> (a<>None -> b=None) ->
 slotRoom P (lastPaid P r rs) G a b /\ readyGap d (visitSlot P r rs G a b).
Proof.
 intros P (D & T) H N. pose proof (tested_last T) as X. change (last (newL (dP d) r rs) 0) with (lastPaid P r rs) in X. fold P in X.
 destruct D as (Sz & _ & Lo & _ & Cap). pose proof Sz as (Reg & _). fold P in Sz,Reg,Cap.
 pose proof (lin3e297_threshold.merge_floor P (dM d) Sz ltac:(lia)) as M0. pose proof (lin3e93_sweep.four_pos (P+P)).
 pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as A0.
 pose proof (Z.mul_nonneg_nonneg _ _ A0 (Z.le_trans _ _ _ Lo (proj1 X))) as Ax.
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ A0 (proj2 X)) as Am.
 destruct (lin3e38_lvk.costs_R P Reg) as (HK & HU & HO).
 unfold readyGap in *. fold P in H |- *. destruct a as [g|].
 - rewrite (N ltac:(discriminate)) in *. cbn [GI] in H. destruct H as [-> H].
   split;[split;[reflexivity|split;[reflexivity|]]|].
   + unfold lin3e772_index.chargeAt,MRof in *. split;lia.
   + cbn [visitSlot nextSlot nextList GI]. unfold middleFee. change (last (newL P r rs) 0) with (lastPaid P r rs).
     change (KR P+tollL P+4+4^Z.of_nat P<=Z.of_N (Z.to_N ((128*4^Z.of_nat P+1)*lastPaid P r rs+OGc (S P) (KR P)))).
     pose proof (lin3e38_lvk.OG_R P Reg). pose proof (lin3e38_sz.A_big P Reg).
     pose proof (lin3e38_sz.KR_R P Reg). pose proof (lin3e38_sz.UK_R P Reg) as Uk. pose proof (lin3e38_sz.L_A P Reg).
     pose proof (Z.mul_le_mono_nonneg_r 1000000 (4^Z.of_nat P) (4^Z.of_nat P) ltac:(lia) ltac:(lia)). lia.
 - rewrite lin3e93_sweep.p4plus,lin3e93_sweep.p4_eq in M0.
   pose proof (Z.mul_le_mono_nonneg_r 1000000 (4^Z.of_nat P) (4^Z.of_nat P) ltac:(lia) (lin3e38_sz.A_big P Reg)).
   assert (Wide:KR P+tollL P+4+4^Z.of_nat P<=Z.of_N G) by (destruct b;[exact H|unfold GI,B0of in H;lia]).
   split;[cbn [slotRoom];lia|].
   cbn [visitSlot nextSlot nextList GI]. unfold hold. change (last (newL P r rs) 0) with (lastPaid P r rs).

   destruct b;(split;[reflexivity|]);[unfold gz;lia|].
   unfold GI,B0of in H.
   unfold gz. lia.
Qed.
End lin3e525_tick.

Module lin3e276_stop.
Import lin3e20_zone lin3e229_hit lin3e230_cost lin3e237_value lin3e233_middle lin3e276_enter lin3e232_high lin3e93_sweep.
Local Open Scope Z_scope.
Definition short_input P x g gf :=
 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2) /\
 2*thirdGap P gf<p4 (S (Pnx P)).
Lemma measured_short P x g gf s m e :
 (5<=P)%nat -> short_input P x g gf ->
 0<=hitValue P x (Z.of_N g) -> childRoom P gf ->
 measured_child P x g s m e ->
 let q:=S (Pnx P) in let G:=childGap P gf e in
 middle q (atOdd q s G).
Proof.
 intros J (D & W) C U (_ & Fe & E & _) q G. unfold childRoom in U. fold q in U,Fe.
 unfold price3,pc3 in E.
 pose proof (high_region P _ J D) as T.
 pose proof (high_ceiling P _ C) as V.
 fold q in T,V,W,E.
 assert (Q:(5<=q)%nat) by (unfold q,Pnx;lia).
 pose proof (lin3e38_lvk.p4_lin q Q) as X. rewrite <-p4_eq in X.
 unfold middle,atOdd,G,childGap. rewrite Z2N.id by lia. rewrite fourS.
 clear - T V W Q X U Fe E. lia.
Qed.
End lin3e276_stop.

Module lin3e526_child.
Import lin3t_round lin3r13_psi lin3e11_inv lin3e41_tow lin3e229_hit lin3e230_enter lin3e237_value lin3e525_tick lin3e276_trail lin3e276_value
 lin3e276_enter lin3e230_cost lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque thirdGap KR lin3e27_merge.OGc lin3e27_merge.PEc lin3r13_psi.psi hitValue.
(* The two bounds of the child law on the value that the price x and the gap g leave for the child. *)
Definition slotReady P x g :=
 let y:=hitValue P x (Z.of_N g) in 3<=y /\ 15*y<44*4^Z.of_nat (2*S P+2).
Definition route P x g :=
 let n:=(2*S P+2)%nat in let y:=hitValue P x (Z.of_N g) in
 3<=y /\ 2*y<=5*4^Z.of_nat n.
(* What the call at a slot (sixGap P,g,gf) asks of a row, paid or not. The
   child takes the balance `further` and pays the token back. *)
Definition readyRow d r rs g gf := let P:=dP d in let x:=lastPaid P r rs in
 shortScan P (dlo d) r rs /\ 15*lin3e772_index.chargeAt P x<=352*4^Z.of_nat P /\ 4^Z.of_nat P<=Z.of_N g /\ slotReady P x g /\ childRoom P gf.
(* `route` is stronger than the child law asks: it also makes the gap that
   comes back large enough for the next three visits. *)
Lemma paid_ready d r rs g gf : let P:=dP d in
 budgeted d r rs -> 4^Z.of_nat P<=Z.of_N g -> route P (lastPaid P r rs) g -> childRoom P gf -> readyRow d r rs g gf.
Proof.
 intros P B Hg [L W] U. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (2*S P+2)) ltac:(lia) ltac:(lia)).
 split;[exact (paid_short _ _ _ B)|]. split.
 - assert (T:lastPaid P r rs<=dM d) by exact (proj2 (lin3e525_pass.tested_last (proj2 B))).
   pose proof (proj2 (proj2 (proj2 (proj2 (proj1 B))))) as Cap. pose proof (Z.pow_nonneg 4 (Z.of_nat P)). unfold P,lin3e772_index.chargeAt in *. lia.
 - split;[exact Hg|]. split;[unfold slotReady,P in *;lia|exact U].
Qed.
Lemma ready_child d r rs g gf s n Y : let P:=dP d in let x:=lastPaid P r rs in
 readyRow d r rs g gf -> (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs u m e,left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m e /\
 Z.of_N (childGap P gf e)-Z.of_N (bOf (S (Pnx P)) u)=further P x g gf /\
 forall l Rt, upAt P l s n Y (denZ P [(gapsOf P rs++[sixGap P],Some g,Some gf)] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) u m (childGap P gf e) (den Rt 0inf).
Proof.
 intros P x (Scan & Band & Hg & W & U) S0 R. pose proof (proj1 (proj1 Scan)).
 destruct (cross_merge P (dlo d) r rs s n Y Scan Band S0 R) as (Bs & a & b & h & rho & m & c & X & M & Z0 & C).
 destruct W as [W0 W1]. fold P x in W0,W1,C,U,M,X,Hg. pose proof (proj2 C) as Q.
 pose proof (proj1 M) as I. pose proof (proj1 (proj2 M)) as Cg. assert (Hc:(c<=g)%N) by (clear - Cg Hg;lia).
 assert (J:(2*S P+2)%nat=S (pc3 P)) by (unfold pc3;lia). replace (PEof P) with (S (pc3 P)) in I,Q by (unfold PEof,pc3;lia). rewrite J in W1.
 assert (E:psi (FE (S (pc3 P)) tE) rho-Z.of_N (g-c)+4*Z.of_nat (S (pc3 P))+8=hitValue P x (Z.of_N g)) by (with_strategy transparent [hitValue] unfold hitValue;rewrite J,N2Z.inj_sub by lia;lia).
 destruct (lin3e16_lives.child_lives (pc3 P) rho (g-c)%N ltac:(unfold pc3,P;lia) I) as (u & inc & e & HC);
  [cbv zeta;rewrite E;lia|cbv zeta;rewrite E;exact W1|].
 assert (Z1:(2*pc3 P+3)%nat=S (Pnx P)) by (unfold pc3,Pnx;lia).
 pose proof (proj1 HC) as T. pose proof (proj1 (proj2 HC)) as Fe. rewrite Z1 in T,Fe.
 assert (Child:measured_child P x g u (inc+m) e) by exact (conj T (conj Fe (child_account P x g rho m c u inc e Hc C HC))).
 exists Bs,u,(inc+m)%N,e. split;[exact Z0|]. split;[exact (proj1 X)|]. split;[exact Child|]. split.
 - pose proof (lin3e277_balance.measured_bill _ _ _ _ _ _ Child). unfold further,childGap,childRoom in *. lia.
 - exact (enter_child P s n Y _ g gf Bs a b h rho m c u inc e X M Hc HC U).
Qed.
End lin3e526_child.

Module lin3e537_cross.
Import lin3e34_tr lin3e41_tow lin3e288_class lin3e525_tick.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma lone_range d r : budgeted d r [] ->
 0<=r /\ 4*r<=4^Z.of_nat (dP d).
Proof.
 intros [K [_ B]].
 change (newL (dP d) r []) with [r] in B. inversion B as [|? ? [R _] _].
 pose proof (max_width d K). pose proof (proj1 (proj2 (proj2 K))). lia.
Qed.
End lin3e537_cross.

Module lin3e304_many.
Import lin3e38_lvl lin3e39_inst lin3e27_geo.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition threshold ka i :=
 let P:=PL ka (S i) in
 let M:=((4^Z.of_nat P-(12*Z.of_nat P+16))/4)%Z in
 vL (lamT i) (kapT ka i) (M+1).
Local Opaque lamT kapT PL vL.
End lin3e304_many.

Module lin3e302_positive.
Import lin3e27_geo lin3e302_slope lin3e302_pure.
Local Open Scope Z_scope.
(* A row contributes two factors of the form w*(a-1)-1, one at
   growth l and one at growth l*mu. Their leading terms have the
   same signs and their low residues are both minus one. *)
Definition adjusted (w a:Z) := w*(a-1)-1.
Definition pairGain (l X:Z) :=
 spread l*adjusted (128*X) l*adjusted (2048*X^2) (l*muL l).
Lemma factor_product P l :
 factor P l=spread l*(muL l^2*pairGain l (4^Z.of_nat P)).
Proof.
 unfold factor,multiplier,pairGain,adjusted.
 replace (4^Z.of_nat (2*P+5)) with (1024*(4^Z.of_nat P)^2).
 2:{ rewrite <-Z.pow_mul_r by lia. change 1024 with (4^5).
     rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 unfold slope,spread,lamNext,muL. ring.
Qed.
Lemma pair_mod l x : exists z,pairGain l x=spread l+z*x.
Proof.
 exists (spread l*(128*(l-1)*adjusted (2048*x^2) (l*muL l)-2048*x*(l*muL l-1))).
 unfold pairGain,adjusted. ring.
Qed.
Lemma spread_mm l : spread l*(l-1)=(l*muL l)*(l*muL l)-1.
Proof. rewrite Z.mul_comm,<-spread_split. unfold lamNext. ring. Qed.
Lemma spread_size l : 2<=l -> 0<=spread l<=32*l^3.
Proof. intro L. unfold spread,muL. nia. Qed.

(* In units of the new width each part of the gain retains at least
   seven eighths of its leading term. Their product retains 49/64,
   which covers the three quarters needed to pay a tie. *)
Lemma gain_band l X : 2<=l -> 1<=X ->
 let m:=l*muL l in let Y:=65536*X^3 in
 3*Y*m^3<=pairGain l X<=4*Y*m^3.
Proof.
 intros L H m Y. assert (M:10<=m) by (unfold m,muL;nia).
 pose proof (spread_mm l) as S. fold m in S.
 assert (A:112*X*(m*m)<=spread l*adjusted (128*X) l<=128*X*(m*m)).
 { unfold adjusted. rewrite Z.mul_sub_distr_l,Z.mul_1_r.
   replace (spread l*(128*X*(l-1))) with (128*X*(m*m-1)) by (rewrite <-S;ring).
   pose proof (proj1 (spread_size _ L)). clearbody m. clear Y. nia. }
 assert (B:1792*X^2*m<=adjusted (2048*X^2) m<=2048*X^2*m).
 { unfold adjusted. assert (P:1<=X^2) by nia. clear - M P.
   set (y:=X^2) in *. clearbody y m. nia. }
 unfold pairGain. fold m.
 assert (P:0<=112*X*(m*m)) by (clear - H M;nia).
 assert (Q:0<=1792*X^2*m) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|lia]).
 pose proof (Z.mul_le_mono_nonneg _ _ _ _ P (proj1 A) Q (proj1 B)).
 pose proof (Z.mul_le_mono_nonneg _ _ _ _ (Z.le_trans _ _ _ P (proj1 A)) (proj2 A)
   (Z.le_trans _ _ _ Q (proj1 B)) (proj2 B)).
 unfold Y. replace (m^3) with (m*m*m) by ring. replace (X^3) with (X*X^2) by ring. lia.
Qed.

(* In units of the new width, the opening multiplier is between
   three and eight. Here mu is the marked multiplier and lamNext is the next plain one. *)
Lemma opening_band P l : 2<=l ->
 let W:=2^16*(4^Z.of_nat P)^3*muL l^3*lamNext l^2 in
 3*W <= factor P l <= 8*W.
Proof.
 intro L. set (X:=4^Z.of_nat P).
 assert (H:1<=X) by (unfold X;apply (Z.pow_le_mono_r 4 0);lia).
 set (m:=l*muL l).
 assert (S:muL l^3*m<=spread l*muL l^2<=2*(muL l^3*m)) by
   (unfold m,spread,muL;clear - L;nia).
 destruct (gain_band l X L H) as [Lo Hi]. fold m in Lo,Hi.
 assert (M:0<=m) by (clear - L;unfold m,muL;nia).
 assert (N:0<=muL l^3*m) by (apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;unfold muL;lia|exact M]).
 rewrite factor_product,Z.mul_assoc. fold X. change (lamNext l) with (m^2).
 assert (D:0<=3*(65536*X^3)*m^3) by (clear - H M L;repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia).
 split.
 - eapply Z.le_trans;[|exact (Z.mul_le_mono_nonneg _ _ _ _ N (proj1 S) D Lo)].
   apply Z.eq_le_incl. ring.
 - eapply Z.le_trans;[exact (Z.mul_le_mono_nonneg _ _ _ _
     (Z.le_trans _ _ _ N (proj1 S)) (proj2 S) (Z.le_trans _ _ _ D Lo) Hi)|].
   apply Z.eq_le_incl. ring.
Qed.
Lemma factor_pos P l : 2<=l -> 0<factor P l.
Proof.
 intro L. eapply Z.lt_le_trans;[|exact (proj1 (opening_band P l L))].
 pose proof (lamNext_ge l L).
 repeat first [apply Z.mul_pos_pos|apply Z.pow_pos_nonneg];unfold muL;lia.
Qed.
End lin3e302_positive.

Module lin3e309_factors.
Export lin3e309_rate.
Import lin3e309_normalize lin3e224_balance lin3e224_class lin3e302_positive lin3e302_slope lin3e27_geo lin3e83_law lin3e35_kap lin3e38_l1c
 lin3e223_place.
Local Open Scope Z_scope.
Definition base_power ka := 2^pK ka.
Definition root_power ka := 4^Z.of_nat (upperP ka).
Lemma base_four ka : 4^Z.of_nat (PK ka)=16*base_power ka^4.
Proof.
 rewrite lin3e134_tok.pow4_2 by lia. unfold base_power.
 replace (2*Z.of_nat (PK ka)) with (4+pK ka*4) by (unfold PK,pK;lia).
 rewrite Z.pow_add_r,Z.pow_mul_r by (unfold pK;lia). reflexivity.
Qed.
(* The opening uses the same two factors as a row with multiplier
   256. The remaining token polynomial is (20*x+1)*(480*x^2-1). *)
Definition priceGain ka := magnify ka*(17*(5*Bq ka-1)).
Lemma price_factor ka : (3<=ka)%nat ->
 priceGain ka=1021*267911425*pairGain 256 (4^Z.of_nat (PK ka))*
   (17*((20*base_power ka+1)*(480*base_power ka^2-1))).
Proof.
 intro K. unfold priceGain,magnify,upperSlope,Bq,base_power. cbv zeta.
 rewrite (FF_A ka K),!p2_pow,!Z.pow_add_r by (unfold pK;lia).
 rewrite (Z.mul_comm 3 (pK ka)),(Z.mul_comm 2 (pK ka)),!Z.pow_mul_r by (unfold pK;lia).
 unfold pairGain,adjusted,spread,muL. ring.
Qed.
Lemma gain_bounds ka : (3<=ka)%nat ->
 cL20*4096*base_power ka^15<=priceGain ka<=cM10*cT10*4096*base_power ka^15.
Proof.
 intro K. rewrite price_factor by exact K. set (x:=base_power ka).
 assert (X:2^64<=x) by (unfold x,base_power;apply Z.pow_le_mono_r;pose proof (lin3e134_tok.p_big ka K);lia).
 set (a:=4^Z.of_nat (PK ka)).
 replace (1021*267911425*pairGain 256 a)
    with (1021*267911425^2*(128*a*255-1)*(2048*a^2*261375-1))
    by (unfold pairGain,adjusted,spread,muL;ring).
 exact (normalized x a X (base_four ka)).
Qed.
End lin3e309_factors.

Module lin3e549_weight.
Import lin3e41_tow lin3e39_sz lin3e237_value lin3e259_origin lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e27_geo lin3e39_link lin3e39_inst
 lin3e27_merge lin3e302_pure lin3e27_law lin3e16_child lin3e227_upper lin3m2_ahalf.
Local Open Scope Z_scope.
Definition nextCore d := T4G (dlam d) (dkap d).
Definition upMass d := vL (lamNext (dlam d)) (kapLv (dlam d) (dkap d) (dP d)).
Local Opaque KR PEc OGc CD.
Lemma pass_mass d x G u :
 2<=dlam d ->
 15*G=income d x+60 ->
 15*u=15*G+linkPhi d (nextCore d x) ->
 upMass d u=factor (dP d) (dlam d)*vL (dlam d) (dkap d) x.
Proof.
 intros D B R. set (l:=dlam d) in *. set (k:=dkap d) in *. set (P:=dP d).
 assert (I:15*(G+2-6)=income d x) by lia.
 pose proof (sh0G_next l k (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P)) (PEc (S P) (KR P))
  (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)) x (G+2) I) as E.
 replace (G+2-2) with (G) in E by ring.
 unfold nextCore,linkPhi in R. cbv zeta in R. fold P l k in R.
 pose proof (link_pure l k (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P)) (PEc (S P) (KR P))
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P)
  (Z.of_N (LpN (2*P+4))) (T4G l k x) (G) u (FF_LfG P) E R) as H.
 rewrite vL_T4G in H.
 apply (Z.mul_reg_l _ _ (lamNext l));[pose proof (lamNext_ge l D);lia|].
 rewrite (Z.mul_comm (factor _ _)),Z.mul_assoc.
 rewrite (Z.mul_comm (_ * _) (factor _ _)).
 unfold factor,upMass. fold P l k. replace (2*P+5)%nat with (pc3 P+2)%nat by (unfold pc3;lia).
 exact H.
Qed.
End lin3e549_weight.

Module lin3e238_range.
Import lin3e35_hcr lin3e37_lean lin3e38_cyc lin3e38_k2 lin3e38_sz.
Local Open Scope Z_scope.
Lemma kap_positive ka : (3<=ka)%nat -> 1<=kap2K ka.
Proof.
 intro K.
 pose proof (kap2_form (crK ka) (KKv ka) (UKKv ka) (OGK ka) (PEK ka)
   (psiE0K ka) (cOvK ka) (PczK ka) (psiO0K ka) (uEcQK ka) (ccUK ka) (LfK ka) 0) as H.
 fold (kap2K ka) in H.
 pose proof (lin3e38_k2.CON_K ka K) as F. pose proof (hcr0_K ka K) as R.
 pose proof (regP ka K) as J.
 pose proof (A_big _ J). pose proof (n_A _ J). lia.
Qed.
End lin3e238_range.

Module lin3e274_fee.
Import lin3e229_hit lin3e237_value lin3e39_sz lin3e42_fast lin3e257_div lin3e20_zone lin3e274_return lin3e93_sweep.
Local Open Scope Z_scope.
Lemma bill_lower P x g : RegA P ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 2*p4 (Pnx P)+28*Z.of_nat P+81<=bill P x g/15.
Proof.
 intros R H. pose proof (price_floor P x g R H) as A. rewrite fourS in A.
 pose proof (proj2 (exact_fees P x g)) as B.
 destruct R as (C & _ & D).
 assert (E:phi3 P 0= -(28*Z.of_nat P+77)) by exact (psiO0_R P C D).
 assert (F:final3 P=4) by exact (uEcQ_R P C D).
 unfold bill in B |- *. lia.
Qed.
End lin3e274_fee.

Module lin3e297_saved.
Import lin3e9_unit lin3e230_tight lin3e230_cost lin3e227_upper lin3e42_fast lin3e288_reserve lin3e297_threshold lin3e9_inv lin3e93_sweep.
Local Open Scope Z_scope.
Lemma saved_bounds P G a b :
 RegA P -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 Z.of_N G-4096*p4 (P+P)<=thirdGap P (save P G a b)<=Z.of_N G+4*a.
Proof.
 intros R A B U. pose proof (lin3e27_law.U16'_nonneg P) as I0. pose proof (cost_child P R) as C.
 pose proof (cost_merge _ _ R U) as M.
 destruct (costs_positive P (proj1 R)) as [K T].
 pose proof (merge_floor _ _ R B) as V.
 pose proof (four_pos (P+P)) as Pos.
 rewrite p4plus in V,Pos |- *.
 rewrite save_form. unfold thirdGap,hold,gz.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) end.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 lia.
Qed.
End lin3e297_saved.

Module lin3e297_interval.
Import lin3e229_hit lin3e39_sz lin3e42_fast lin3e20_zone lin3e237_value lin3e257_div lin3e274_fee lin3e233_middle lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque price3.
Lemma bill_interval P x g :
 RegA P -> 0<=hitValue P x (Z.of_N g) ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 0<=bill P x g/15<=8*p4 (S (Pnx P)).
Proof.
 intros R L U.
 pose proof (bill_lower _ _ _ R U).
 pose proof (four_pos (Pnx P)). split;[lia|].
 destruct R as [C [_ D]].
 assert (E:phi3 P 0= -(28*Z.of_nat P+77)) by exact (psiO0_R P C D).
 assert (F:final3 P=4) by exact (uEcQ_R P C D).
 pose proof (proj2 (exact_fees P x g)) as B.
 unfold hitValue in L.
 assert (Hi:price3 P x g<=88*p4 (S (Pnx P))) by exact (high_ceiling _ _ L).
 pose proof (lin3e38_lvk.p4_lin (S (Pnx P)) ltac:(unfold Pnx;lia)) as X.
 rewrite <-p4_eq in X. unfold bill in B |- *. unfold Pnx in *. lia.
Qed.
End lin3e297_interval.

Module lin3e305_room.
Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e39_sz lin3e41_fin lin3e42_fast lin3e238_range lin3e40_w4 lin3e304_many.
Local Open Scope Z_scope.
Lemma wide_size P : RegSz P -> 2*(12*Z.of_nat P+16)<=4^Z.of_nat P.
Proof.
 intros [H _]. assert (F:forall n, (4<=n)%nat -> 2*(12*Z.of_nat n+16)<=4^Z.of_nat n).
 { intros n L. induction L.
   - change (2*(12*4+16)<=256). lia.
   - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
 apply F. lia.
Qed.
Local Opaque kap2K CONL PL lamT.
Lemma kap_all ka i : (3<=ka)%nat -> 0<=kapT ka i.
Proof.
 intro K. induction i as [|i IH].
 - change (0<=kap2K ka). pose proof (kap_positive ka K). lia.
 - rewrite kapT_S. set (P:=PL ka (S i)). set (l:=lamT i).
   pose proof (regA_PL ka (S i) K) as R. fold P in R.
   pose proof (lin3e237_budget.row_const P R). pose proof (wide_size P (proj1 R)).
   pose proof (kapLv_form l (kapT ka i) P 0) as B.
   assert (L:2<=l) by apply lamT_ge.
   rewrite Z.mul_0_r,Z.add_0_r in B. rewrite B.
   apply Z.mul_nonneg_nonneg.
   + unfold muL. apply Z.mul_nonneg_nonneg;nia.
   + assert (0-4-CONL P>=0) by lia. nia.
Qed.
Definition row_scale ka i := lamT i * 4^Z.of_nat (PL ka (S i)).
Theorem threshold_room ka i : (3<=ka)%nat -> row_scale ka i < 16*threshold ka i.
Proof.
 intro K. pose proof (wide_size _ (proj1 (regA_PL ka (S i) K))) as R.
 pose proof (kap_all ka i K) as C. pose proof (lamT_ge i) as L.
 unfold row_scale,threshold,vL.
 set (x:=4^_) in *.
 assert (0<=x) by lia. nia.
Qed.
End lin3e305_room.

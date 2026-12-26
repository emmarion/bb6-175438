From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_tow lin3e42_fast lin3e514_deficit lin3e550_first lin3e555_age lin3e570_row lin3e583_four lin3e584_plan lin3e584_row lin3e617_path lin3e619_join lin3e626_kind lin3e628_ratio lin3e635_stream lin3e636_base lin3e636_ports lin3e637_credit lin3e637_depth lin3e638_launch lin3e640_edge lin3e640_stop lin3e643_chain lin3e687_range lin3e690_price lin3e738_exact lin3e756_wide lin3e762_edge lin3e762_ten lin3e763_chain lin3e763_law lin3e763_prices lin3f47_edge lin3i14_e606_gate lin3i14_e626_kind lin3i14_e636_base lin3i14_e636_ports lin3i14_e637_start lin3i14_e638_origin lin3i14_e756_wide lin3i14_e762_depth lin3i14_e762_post lin3i14_f29_edge lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e570_row lin3e583_four lin3e584_row lin3e584_plan lin3e42_fast lin3e550_first lin3e643_chain lin3e555_age lin3e514_deficit lin3e636_base lin3i14_e636_base lin3e635_stream lin3e640_stop lin3e619_join lin3e637_depth lin3e628_ratio.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3b2_rle lin3e636_ports lin3i14_e636_ports lin3e637_credit lin3i14_e637_start lin3i14_e638_origin lin3e638_launch lin3e640_edge lin3i14_e606_gate.
Import ListNotations.
From L3 Require Import lin3i14_e762_depth lin3e762_ten lin3e762_edge lin3e756_wide lin3i14_e756_wide lin3e617_path.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque altitude profile amount firstPrice lin3e565_tail.thirdLength lin3e642_pay.visits_left lin3e583_block.routePaid.
From L3 Require Import lin3e763_chain lin3e763_prices.
Local Open Scope nat_scope.
Local Opaque lin3e644_row.rowFacts lin3e634_seed.next_input fundedRows initialBill lastPrices finalPrice lin3e630_seed.fourFund rowFund.
From L3 Require Import lin3e687_range lin3i14_e762_post lin3i14_e762_depth lin3e643_chain lin3e690_price lin3e619_join lin3e763_law lin3e628_ratio lin3e637_credit lin3i14_e638_origin lin3e626_kind lin3i14_e626_kind.
Local Open Scope nat_scope.
Local Opaque amount altitude profile dP Pnx.
From L3 Require Import lin3i14_f29_edge lin3e738_exact lin3f47_edge.
Local Open Scope nat_scope.
Definition edgeVisitV d r h (A:visitState) s p c :=
 let q:=S (Pnx (dP d)) in
 exists rho v R dst w,rho<4 /\ payBand p q v /\
 suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 c -[tm]->+ dst /\ A R 10 w dst /\ atTen d r h v w /\ exactTen d r h w /\ lastPrices d r h.
Theorem terminal_row_v d r n D Q A s p b R t c :
 let P:=dP d in
 8<=P -> RegA P -> RegA (Pnx P) -> initialBill d r -> lastPrices d r 5 ->
 visits n D Q P (rowIn d r) 10 A ->
 readyChild d r s p b t -> suffix s p=den R 0inf -> A R 1 t c ->
 edgeVisitV d r 5 A s p c.
Proof.
 intros P L G RC Bill F (Flat & Short & _) (Size & Slots) E Start.
 pose proof (proj1 Size) as St.
 destruct (take_short d r s p t A 10 R c L G ltac:(lia) Flat Short Bill St Slots E Start)
   as (rho & Rt & v & z & mid & Digit & Tail & Band & Empty & Run & Next).
 destruct (saved_block d r 5 p Rt v z mid A G RC ltac:(lia) eq_refl
    (proj1 (proj2 St)) (proj1 (proj2 (proj2 St))) Band F Empty Flat Next)
    as (dst & w & Move & End & Out & Ex).
 exists rho,v,Rt,dst,w. exact (conj Digit (conj Band (conj Tail
    (conj (progress_trans _ _ _ _ Run Move) (conj End (conj Out (conj Ex F))))))).
Qed.
Theorem initial_row_v n D d r s p rho b c x :
 let k:=level n in let P:=dP d in let A:=clockState n D P (rowIn d r) in
 7<=k -> firstPrice k x -> clockAt D 10<=x -> due D 10 ->
 RegA P -> RegA (Pnx P) -> lastPrices d r 3 ->
 postShort n D d r s p rho b c ->
 exists v R dst w,payBand p (S (Pnx P)) v /\
 suffix (nextKind s rho) (nextSize s p (S (Pnx P)) rho)=den R 0inf /\
 c -[tm]->+ dst /\ A R 10 w dst /\ atTen d r 3 v w /\ exactTen d r 3 w.
Proof.
 intros k P A K X L U G RC F (Size & Digit & R & v & t & Tail & Pay & Empty & Start).
 pose proof (proj1 Size) as St.
 pose proof (proj1 (clock_visits n D P (rowIn d r) 10 x K X L U)) as Flat.
 destruct (saved_block d r 3 p R v t c A G RC ltac:(lia) eq_refl (proj1 (proj2 St))
    (proj1 (proj2 (proj2 St))) Pay F Empty Flat Start) as (dst & w & Move & End & Out & Ex).
 exists v,R,dst,w. exact (conj Pay (conj Tail (conj Move (conj End (conj Out Ex))))).
Qed.
Definition shiftEdgeV s0 p0 n D z a c :=
 let k:=level n in let d:=originD k z in let r:=originR k z in
 exists s p,match a with
 | 0=>(stableSize s p (S (Pnx (dP d))) /\ fromStart (profile k) (S z) 0 s0 p0 s p) /\
      edgeVisitV d r 3 (clockState n D (dP d) (rowIn d r)) s p c
 | S b=>(stableSize s p (S (Pnx (dP (profile k (S (S z)+b))))) /\ fromStart (profile k) (S z) (S b) s0 p0 s p) /\
      edgeVisitV (profile k (S (S z)+b)) (exitPayAt k z b) 5
      (deepState (profile k) (S (S z)) (entryPay k z) b (phaseStart n D d r)) s p c
 end.
Theorem paid_edge_v n z D a s p digit c :
 let k:=level n in 7<=k -> length D=S (S (S z)) ->
 postShort n D (originD k z) (originR k z) s p digit (k-1) c ->
 priceGuard k D z a -> shiftEdgeV s p n D z a c.
Proof.
 intros k K Len Start T.
 destruct a as [|b].
 - destruct T as ((x & X & L) & U & F). destruct (both_regular k (S z) K) as [G RC].
   destruct (initial_row_v n D _ _ _ _ _ _ c x K X L U G RC F Start)
    as (v & R & dst & w & Band & Tail & Move & End & Ten & Ex).
   exists s,p. split;[exact (conj (proj1 (proj1 Start)) (conj eq_refl eq_refl))|].
   exists digit,v,R,dst,w. exact (conj (proj1 (proj2 Start))
    (conj Band (conj Tail (conj Move (conj End (conj Ten (conj Ex F))))))).
 - destruct T as (F & Bill & Last).
   destruct (shifted_depth z n D s p digit c b 10 K Len Start F)
    as (_ & V & u & y & R & w & mid & PW & Tail & Ready & Move & End).
   set (d:=profile k (S (S z)+b)).
   destruct (both_regular k (S (S z)+b) K) as [G RC].
   assert (M:8<=dP d) by (fold d in G;pose proof (proj1 (proj1 G));lia).
   destruct (terminal_row_v d (exitPayAt k z b) n _ _ _ u y _ R w mid M G RC Bill Last V Ready Tail End)
    as (rho & v & Rt & dst & t & Low & Band & Rear & Path & Out).
   exists u,y. split;[exact (conj (proj1 (proj1 Ready)) PW)|].
   exists rho,v,Rt,dst,t. exact (conj Low (conj Band (conj Rear
    (conj (progress_trans _ _ _ _ Move Path) Out)))).
Qed.
Theorem shifted_edge_v n bare q gd rho src z D a :
 let k:=level n in
 lin3i14_e606_gate.LevelInv n bare q gd rho src -> z+7<=k -> fitsDepth k z bare q gd ->
 length D=S (S (S z)) -> named D (upstairs k) (ageBase k) -> lin3e617_path.due D 3 ->
 priceGuard k D z a ->
 exists c,src -[tm]->+ c /\ shiftEdgeV (nextKind (Swept bare) rho)
   (nextSize (Swept bare) q (altitude k (S z)) rho) n D z a c.
Proof.
 intros k H L B Len N Due Test.
 destruct (shifted_start n bare q gd rho src z H L B)
    as (c & Run & E & digit & Size & _ & Budget & Low & R & v & t & Tail & Pay & Slots & State).
 exists c. split;[exact Run|].
 refine (paid_edge_v n z D a (nextKind (Swept bare) rho)
   (nextSize (Swept bare) q (altitude k (S z)) rho) digit c ltac:(fold k;lia) Len _ Test).
 split;[exact Budget|]. split;[exact Low|]. exists R,v,t.
 refine (conj Tail (conj Pay (conj Slots _))).
 exact (identify_pending _ _ _ E _ _ _ _ _ D State (eq_trans Size (eq_sym Len)) N Due).
Qed.
Definition shiftedTenV s0 p0 n D z a dst :=
 let k:=level n in let d:=profile k (S z+a) in
 let r:=match a with 0=>originR k z | S b=>exitPayAt k z b end in
 let A:=phaseStart n D (originD k z) (originR k z) in
 let B:=match a with
 | 0=>clockState n D (dP d) (rowIn d r)
 | S b=>deepState (profile k) (S (S z)) (entryPay k z) b A end in
 let q:=S (Pnx (dP d)) in
 exists s p rho v R w,rho<4 /\ payBand p q v /\
 suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 B R 10 w dst /\ atTen d r (lastPhase a) v w /\ (stableSize s p q /\
 fromStart (profile k) (S z) a s0 p0 s p) /\ tenExact k z a w.
Theorem finish_shifted_v s0 p0 n D z a c :
 shiftEdgeV s0 p0 n D z a c -> exists dst,c -[tm]->+ dst /\ shiftedTenV s0 p0 n D z a dst.
Proof.
 destruct a as [|b];intros (s & p & St & r & v & R & dst & w & L & B & T & Run & End & Ten & Ex).
 - exists dst. split;[exact Run|]. unfold shiftedTenV,tenExact. rewrite Nat.add_0_r.
   exists s,p,r,v,R,w. exact (conj L (conj B (conj T (conj End (conj Ten (conj St Ex)))))).
 - exists dst. split;[exact Run|]. unfold shiftedTenV,tenExact. rewrite Nat.add_succ_r.
   exists s,p,r,v,R,w. exact (conj L (conj B (conj T (conj End (conj Ten (conj St Ex)))))).
Qed.
Theorem wide_ten_v n t u g r z h src a D :
 Wide n t u g r z h src -> h<>Early -> FrameGuard (level n) z a D ->
 exists dst,src -[tm]->+ dst /\ shiftedTenV (nextKind (Swept t) r)
   (nextSize (Swept t) u (altitude (level n) (S z)) r) n D z a dst.
Proof.
 intros [H B] Later (L & N & G).
 assert (Age:z+7<=level n /\ fitsDepth (level n) z t u g).
 { destruct h;[| |contradiction];destruct B as (_ & K & F);
   exact (conj K (proj2 (bracket _ _ _ _ _) F)). }
 assert (Due:lin3e617_path.due D 3).
 { destruct a as [|b].
   - exact (lin3e619_join.paid_prefix D 3 10 ltac:(lia) (proj1 (proj2 G))).
   - destruct G as ((I & M & X & Due & _) & _).
     exact (lin3e619_join.paid_prefix D 3 (parent_age 3 (horizon b 10))
       ltac:(unfold parent_age;lia) Due). }
 destruct (shifted_edge_v n t u g r src z D a H (proj1 Age) (proj2 Age) L N Due G)
   as (c & Run & Edge).
 destruct (finish_shifted_v _ _ _ _ _ _ _ Edge) as (dst & Step & End).
 exists dst. exact (conj (progress_trans _ _ _ _ Run Step) End).
Qed.
Theorem wide_age_ten_v n t u g r z h src :
 let k:=level n in Wide n t u g r z h src -> h<>Early ->
 exists dst,src -[tm]->+ dst /\ shiftedTenV (nextKind (Swept t) r)
   (nextSize (Swept t) u (altitude k (S z)) r) n (windowRows k z) z (k-7-z) dst.
Proof.
 intros k W H. assert (L:z+7<=k).
 { destruct W as [_ G]. destruct h;[exact (proj1 (proj2 G))|exact (proj1 (proj2 G))|contradiction]. }
 assert (E:k=z+(k-7-z)+7) by lia.
 exact (wide_ten_v _ _ _ _ _ _ _ _ _ _ W H (proj2 (exact_frame k z _ E) (window_prices _ _ _ E))).
Qed.

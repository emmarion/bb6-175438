(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import d0_to_e18_cycle e0_to_e0_fastphi e110_to_e766_turn e112_to_e216_room e121_to_e202_path e136_to_e608_balance e137_to_e293_walk
 e197_to_e356_size e201_to_e203_parent e206_to_e482_bill e206_to_e618_low e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e235_to_x75_room
 e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e27_to_e38_up e305_to_e311_small e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows
 e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e407_to_e490_ten e445_to_i49_final e494_to_h10_route e495_to_e498_short
 e508_to_e510_size e516_to_e581_gate e53_to_e231_rear e540_to_e559_prefix e558_to_e583_call e560_to_e565_chain e595_to_e595_mass e595_to_e595_range
 e83_to_e105_model e89_to_e493_accept h17_to_x17_mark.
From L3 Require lin3h14_open lin3e540_visit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3ex6u_c_h50_bridge.
Import lin3e583_lift lin3e573_order lin3e573_land lin3e562_fields Znumtheory Zpow_facts lin3e93_sweep lin3e41_tow lin3e537_cross lin3e34_tr lin3e27_geo
 lin3e587_inside lin3h32_line lin3e229_hit lin3e582_route lin3e583_four lin3e583_block lin3e570_row lin3e570_slots lin3e530_ledger lin3e566_core
 lin3h50_bridge lin3e271_full lin3e391_narrow lin3e570_block.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Section Bridge.
Variable e : ldat.
Variables W r : Z.
Variable U : nat.
Hypothesis R : lin3x17_row.rowPrefix e W r U.
Local Notation P := (dP e).
Local Notation l := (dlam e).
Local Notation kp := (dkap e).
Lemma base_mass : vL l kp r=W.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 R))))). Qed.
Lemma input_mass u : massG e W (l^Z.of_nat u) (rowIn e r u).
Proof. unfold massG,rowIn. rewrite vL_input,base_mass. reflexivity. Qed.
Lemma rect_marker u j : (j<=u)%nat -> massG e W (cfL l u j) (valueAt e r u j).
Proof.
 intro J. unfold massG. rewrite <-base_mass. exact (mass_mark e r u j (proj1 R) J).
Qed.
Lemma rect_capital : 0<=capital e r.
Proof. unfold capital. rewrite base_mass. exact (proj1 (proj2 (proj2 R))). Qed.
(* The marker tests do not depend on the length of the prefix. *)
Theorem fund_through m : rowPrice e r m<=dM e -> lin3x17_row.rowPrefix e W r m.
Proof.
 intro Pm. pose proof R as (D & Reg & B & [Min _] & T).
 exact (conj D (conj Reg (conj B (conj (conj Min Pm) T)))).
Qed.
Theorem rect_fund u : (u<=U)%nat -> rowFund e r u.
Proof.
 intro H. pose proof R as (D & Reg & _ & Range & _ & Test & _).
 refine (fund_inside e r U u D Reg rect_capital Range H _).
 intros j J v B. pose proof (Nat.Div0.mul_div_le u 2).
 exact (proj2 (Test u j v ltac:(lia) (rect_marker u j ltac:(lia)) B)).
Qed.
Lemma price_mass u : massG e W (cfL l u (u/2)) (rowPrice e r u).
Proof. apply rect_marker. apply Nat.Div0.div_le_upper_bound;lia. Qed.

(* A pair starts at an even date i. Both prices are in column
   i/2, including the initial pair in column zero. *)
Lemma rect_window i p : (i/2=S i/2)%nat -> priceAccepts e r i p.
Proof.
 intro Same. pose proof R as (_ & _ & _ & _ & _ & _ & Cert).
 pose proof (price_mass (S i)) as H. rewrite <-Same in H.
 exact (Cert i (i/2)%nat _ _ p ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia) (price_mass i) H).
Qed.
Theorem rect_pair i : (i/2=S i/2)%nat -> (S (S i)<=U)%nat ->
 let x:=rowPrice e r (S (S i)) in let g:=train_cost P (rowPrice e r i) (rowPrice e r (S i)) in
 route P x g /\ 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2).
Proof.
 intros Same Bound x g. pose proof (proj1 (proj2 R)) as Reg.
 pose proof (rect_fund i ltac:(lia)) as F. pose proof (rect_fund (S i) ltac:(lia)) as G.
 destruct (price_bounds _ _ _ G) as [A C].
 pose proof (row_order e r i (S (S i)) (proj1 R) rect_capital ltac:(lia)) as Order.
 pose proof (narrow_value e _ _ _ (proj1 R) Reg (conj (proj1 (price_bounds _ _ _ F)) Order) A C
   (proj2 (price_bounds _ _ _ (rect_fund (S (S i)) Bound)))) as B.
 refine (conj (accepted_route _ _ _ B _) (proj2 B)).
 change (lin3e581_paid.accepts P (hitValue P x (Z.of_N g))). unfold g,x.
 rewrite (price_hit e r i _ Reg F G) in B |- *.
 exact (rect_window i x Same (proj1 B)).
Qed.
Theorem rect_hit n : (n mod 2=1)%nat -> (n+3<=U)%nat ->
 fourFund e r n /\ 4*hitValue P (rowPrice e r (n+3)) (Z.of_N (feeAt e r n))<=p4 (2*S P+2).
Proof.
 intros Odd H. destruct (odd_offsets n Odd) as (A & B & _).
 pose proof (rect_pair (S n) (eq_trans (eq_sym A) B) ltac:(lia)) as [L T].
 unfold fourFund. replace (n+3)%nat with (S (S (S n))) by lia.
 split;[split;[|exact L]|exact T]. intros i I. apply rect_fund;lia.
Qed.
Theorem rect_paid h : (8+4*h<=U)%nat -> routePaid e r h.
Proof.
 intro H. refine (proj1 (rect_hit (localDate h) _ _));unfold localDate;[|lia].
 symmetry. apply (Nat.mod_unique _ _ (2+2*h));lia.
Qed.
Theorem rect_lone : loneAdmission e r.
Proof. exact (rect_fund 0 ltac:(lia)). Qed.
Theorem rect_bill : (4<=U)%nat -> initialBill e r.
Proof. exact (rect_hit 1 eq_refl). Qed.
Lemma rect_last : (9<=U)%nat -> lastPrices e r.
Proof.
 intro H. split;[exact (proj1 (rect_hit 3 eq_refl ltac:(lia)))|].
 intros i Hi. apply rect_fund;lia.
Qed.
End Bridge.
End lin3ex6u_c_h50_bridge.

Module lin3h52_chain.
Import lin3r_rules lin3e20_zone lin3e221_loop lin3e223_place lin3e549_bounds lin3e540_start lin3e636_base
 lin3h05_origin lin3h07_free lin3h15_e504_hist lin3h17_e546_gate lin3h17_e546_cut lin3h18_cycle lin3h20_cycle
 lin3h52_root lin3h50_lift lin3e540_visit.
Local Open Scope nat_scope.
Local Opaque roomAtO rootLimit.
Import lin3e39_inst lin3e41_fin lin3e570_row lin3h22_values.
(* The opening is the first call amount itself. Each later visit
   multiplies its mass by lam3, for either starting price. *)
Theorem over_amountL o k u : 4<=k -> @rootLimit o k (4*S (S u)+2) ->
 @amtD o k (2*u+4)=rowIn (d3K k) (@amountAt o k 0) u.
Proof.
 intros K L. replace (2*u+4) with (2*S u+2) by lia. rewrite amt_call.
 pose proof (@prior_limit o k (4*S (S 0)+2) (4*S (S u)+2) K ltac:(lia) L) as L0.
 apply (lin3h50_bridge.vL_inj lam3 (kap3K k));[exact lin3e40_l3.lam3_ge|].
 change (rowIn (d3K k) (@amountAt o k 0) u) with (lin3e530_ledger.inputAt lam3 (kap3K k) (@amountAt o k 0) u).
 rewrite lin3h50_bridge.vL_input,(@lin3h20_adm.call_mass o k u K L),
   (@lin3h20_adm.call_mass o k 0 K L0),Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
Lemma call_price o k j : 4<=k -> @rootLimit o k (callDate j) ->
 rowIn (d3K k) (@amountAt o k 0) j=@amtD o k (2*S j+2).
Proof.
 intros K L. replace (2*S j+2) with (2*j+4) by lia. symmetry.
 exact (over_amountL o k j K (@prior_limit o k (4*S (S j)+2) (callDate j) K ltac:(unfold callDate;lia) L)).
Qed.
(* A paid visit leaves at least one more turn on the tape.
   The price grows by almost 37 bits per visit, the room test by 36. *)
Lemma paid_room o n j q : 5<=level n -> q<=S j ->
 @rootLimit o (level n) j -> roomAtO o n q.
Proof.
 intros K Q Paid. apply lin3e548_count.room_bound. set (k:=level n) in *.
 pose proof (lin3e641_seed.budget_size k ltac:(lia)).
 pose proof (lin3e641_seed.age_five k K). destruct j as [|j];[lia|].
 pose proof (proj1 (lin3e547_bounds.root_bits k j ltac:(lia))
   (Z.le_trans _ _ _ (proj2 (lin3h68_root.cost_window o k j ltac:(lia))) Paid)). lia.
Qed.
Definition funded o n m := @rootLimit o (level n) (callDate m) /\ roomAtO o n (callDate m).
(* Both openings run through root date 4B+15. At level five B=48
   and the price bound for date 207 has just one bit to spare. *)
Lemma scheduled o n : 5<=level n -> funded o n (lin3xw3_top.start (level n-4)).
Proof.
 intro K. set (k:=level n) in *.
 rewrite lin3xw3_top.start_age. unfold funded,callDate. fold k.
 pose proof (lin3e641_seed.budget_size k ltac:(lia)).
 pose proof (lin3e641_seed.age_five k K).
 split.
 - refine (Z.le_trans _ _ _ (proj1 (lin3h68_root.cost_window o k _ ltac:(lia))) _).
   refine (lin3e547_bounds.safe_date k _ ltac:(lia) _). lia.
 - apply lin3e548_count.room_bound. fold k. lia.
Qed.

Section Root.
Variables (o:bool) (n m:nat).
Local Notation k := (level n).
Local Notation P := (upperP k).
Local Notation g := (@due o k).
Local Notation f := (rowIn (d3K k) (@amountAt o k 0)).
Hypothesis H : funded o n m.
Let K : 4<=k. Proof. unfold level. lia. Qed.
Let visit j (J:j<m) := call_price o k j K
 (@prior_limit o k (callDate j) (callDate m) K ltac:(unfold callDate;lia) (proj1 H)).
Lemma root_steps F E A : canStep F P g (callDate m) E A ->
 canStep F (Pnx P) f m E (fun a p=>atCall o n (A a p)).
Proof.
 intros Step j a p t b e v c J Cap One Start.
 unfold atCall in Start |- *. set (D:=2*S j+2) in *.
 rewrite (visit j J) in One.
 pose proof (@root_turn o F k D a p t b e v K (even_date j)
    (@prior_limit o k (2*(D+2)+3) (callDate m) K ltac:(unfold D,callDate;lia) (proj1 H)) One) as Four.
 replace (callDate j) with (2*D+3) in Start by (unfold D,callDate;lia).
 replace (2*S (S j)+2) with (D+2) by (unfold D;lia).
 replace (callDate (S j)) with (2*D+3+4) by (unfold D,callDate;lia).
 exact (run_plan Step Four Start ltac:(unfold D,callDate;lia) Cap).
Qed.

Let Flat := free_steps o n (callDate m)
 (earlier_roomO o n _ _ (Nat.le_sub_l _ _) (proj2 H)).

(* The root pays first and spends its three quiet turns afterwards.
   Keep the issue pointwise so the top row can use the actual digit. *)
Lemma root_issue D X j t : j<m ->
 issue P g D X (freeAtO o n) (callDate j) (@rowD o k (2*S j+2) t) ->
 issue (Pnx P) f D (atCall o n X) (callState o n) j t.
Proof.
 intros J Pay wf c Tok Start. unfold atCall in Start.
 rewrite (visit j J) in Tok. set (u:=2*S j+2) in *.
 replace (callDate j) with (2*u+3) in Start,Pay by (unfold u,callDate;lia).
 pose proof (@call_data o k u t K (even_date j)
    (@prior_limit o k (2*u+3) (callDate m) K ltac:(unfold u,callDate;lia) (proj1 H))) as Frame.
 destruct (Pay _ c (carry_exit Frame Tok) Start) as (a & R & mid & Price & Rear & Move & End).
 replace (S (2*u+3)) with (2*(u+2)) in End by lia.
 pose proof (@start_three o k u (wf a) K (even_date j)
    (@prior_limit o k (2*(u+2)+3) (callDate m) K ltac:(unfold u,callDate;lia) (proj1 H))) as Three.
 destruct (run_plan (Flat R) (bills_plan o regularFees k _ 3 _ _ Three false 0)
    End ltac:(unfold u,callDate;lia) (le_n _)) as (dst & Run & Done).
 exists a,R,dst. split;[exact Price|]. split;[exact Rear|]. split.
 - exact (progress_evstep_trans _ _ _ _ Move Run).
 - unfold callState,atCall,rowD. replace (2*S (S j)+2) with (u+2) by (unfold u;lia).
   rewrite Nat.add_sub. replace (callDate (S j)) with (2*(u+2)+3) by (unfold u,callDate;lia). exact Done.
Qed.
Lemma root_flat : flatVisits (Pnx P) f m (callState o n).
Proof.
 intro R. exact (root_steps regularFees 0 (fun _ _=>freeAtO o n R) (Flat R)).
Qed.
Theorem root_service F E D L A :
 canStep F P g (callDate m) E A -> canPay P g (callDate m) D (A true E) (freeAtO o n) ->
 (forall R,rear D R -> canPay P g (callDate m) L (freeAtO o n R) (freeAtO o n)) ->
 serves F (Pnx P) f m E D L (fun a p=>atCall o n (A a p)) (callState o n).
Proof.
 intros Step Pay Last. split;[exact (root_steps _ _ _ Step)|]. split.
 - intros j t J. apply (root_issue D (A true E) j t J). apply Pay. unfold callDate. lia.
 - split;[exact root_flat|]. intros R Tail j t J.
   apply (root_issue L (freeAtO o n R) j t J). apply (Last R Tail). unfold callDate. lia.
Qed.
End Root.
End lin3h52_chain.

Module lin3h53_stack.
Import lin3e41_tow lin3e636_base lin3e636_ports lin3xw3_top.
Local Open Scope nat_scope.
(* A saved row adds one condition to the visit of its caller.
   The return starts with exactly the resulting visit. *)
Fixpoint layersAt (D:nat->ldat) (R:nat->Z) i a (A:visitState) : visitState :=
 match a with
 | 0 => A
 | S l => layersAt D R (S i) l (overV A (D i) (R i))
 end.

Lemma layers_change D R i a (A B:visitState) :
 (forall T z c,A T (start a) z c -> B T (start a) z c) ->
 forall T w c,layersAt D R i a A T 10 w c -> layersAt D R i a B T 10 w c.
Proof.
 revert i A B. induction a as [|a IH];intros i A B H;[exact H|].
 cbn [layersAt]. apply IH. rewrite start_S in H.
 intros T w c (z & Over & X). exists z. exact (conj Over (H _ _ _ X)).
Qed.

End lin3h53_stack.

Module lin3h56_five.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e536_flow lin3e537_cross lin3e521_scale lin3e560_bank lin3e560_gap
 lin3e570_row lin3e570_chain lin3e572_start lin3e583_block lin3e583_four lin3e583_nine lin3e233_train lin3h12_route.
Local Open Scope nat_scope.
Import lin3e221_loop lin3e223_place lin3e230_fire lin3e233_mark lin3e255_tick lin3e366_train lin3e526_stop lin3e540_visit
 lin3e583_pass lin3e626_leaf lin3h15_e504_hist lin3h17_e546_gate.
Definition fees (o:bool) := if o then irregularFees else regularFees.
Definition priceHeight (o:bool) j p := if o then S (z3 j p) else sizeD j p.
Lemma short_price o d row r h :
 let j:=S (Pnx (dP d)) in let z:=priceHeight o j (h-2) in
 let a:=shortFee (fees o) j (h-2) (leafReading [d] [row] r) (leafMass [d] [row] r) in
 RegA (dP d) -> shortPath d [] row [] r -> scales3 j (h-2) ->
 j+3<=z /\ strongPrice z (Z.to_nat a).
Proof.
 intros j z a R T Sc. destruct (lin3e582_cap.short_register _ _ _ R T) as [M B].
 split.
 - unfold z,priceHeight,sizeD,z3. destruct o;lia.
 - destruct o;[exact (lin3h12_token.exit_price _ _ _ _ Sc M B)|exact (lin3e582_cap.return_price _ _ _ _ Sc M B)].
Qed.

(* Both roots start with three ascents, pay the short register at
   date three, then take seven visits to the same first call. *)
Lemma root_seed o n y h :
 let k:=level n in let P:=upperP k in let C:=Pnx P in let j:=third k in
 let z:=priceHeight o j (h-2) in let g:=@due o k in let d:=root k in
 let row:=@lin3h16_e526_test.requestRow o k y in let start:=lin3e227_start.zStart k y in
 4<=k -> @rootLimit o k 11 -> scales3 j (h-2) -> spacing C z ->
 (@lin3h15_e525_depth.bills o k 0 3 start (zoneT [d] [row] []) /\ shortPath d [] row [] (g 3)) ->
 exists v,narrowSeed C v /\ rowPlan (fees o) P g 0 11 true h start false (sizeD j (h-2))
   (@lin3h52_root.rowD o k 4 (singleton C v)).
Proof.
 intros k P C j z g d row start K Lim Sc Space [Three Stop].
 set (a:=shortFee (fees o) j (h-2) (leafReading [d] [row] (g 3)) (leafMass [d] [row] (g 3))).
 destruct (short_price o d row (g 3) h (regA_PL k 1 ltac:(lia)) Stop Sc) as [Z Price].
 change (j+3<=z) in Z.
 pose proof (lin3h17_base.loaded_at k (S z) (Z.to_nat a) ltac:(lia) (proj1 Price)) as Load.
 pose proof (proj1 (@lin3h17_e595_handoff.seven_calls o k (Z.to_nat a) K Lim Load)) as Seven.
 exists (@lin3h17_e513_gap.rest o k 2 (Z.to_nat a)). split.
 - exact (@lin3h18_call.short_rest o k 2 z _ K
     (@lin3h17_e546_cut.prior_limit o k 7 11 K ltac:(lia) Lim) Space
     ltac:(change (j+2<=z);lia) Price).
 - apply (plan_join (fees o) _ _ 0 3 8 _ _ _ _ _ _ _ _ _
     (lin3e540_start.bills_plan o (fees o) k 0 3 _ _ Three true h)).
   exists false,(sizeD j (h-2)),(@lin3h15_e505_step.line o k 4 (lin3e512_turn.refreshed 2 (Z.to_nat a)) []).
   split;[|exact (lin3e540_start.bills_plan o (fees o) k 4 7 _ _ Seven false (sizeD j (h-2)))].
   rewrite <-(@lin3e559_return.clear_request o k y d a K eq_refl).
   exact (shortAt (fees o) P (g 3) d [] row [] h eq_refl Stop Sc).
Qed.

Lemma contact_ready o d r p v :
 let P:=dP d in
 RegA P -> spacing P p -> loneAdmission d r -> narrowSeed P v ->
 contactReady (fees o) P p r v.
Proof.
 destruct o;[|exact (regular_contact d r p v)]. intros P R S0 A N.
 assert (Sc:lin3e240_guard.scales4 (PEof P) p) by (unfold spacing,lin3e240_guard.scales4 in *;lia).
 destruct (lone_range d r A) as (_ & X0 & X1).
 pose proof (proj2 (lin3e306_gap.exact_gap P v (seed_short P v N))) as G.
 split;[exact Sc|].
 exact (lin3h10_token.frozen_price P p r _ R X0 X1 Sc (lin3e537_contact.lone_band d r _ R A G)).
Qed.

(* After the same four visits on either path the short register
   pays for four more. The price determines the next narrow seed. *)
Import lin3e570_slots lin3e34_tr.
Lemma next_narrow o d r p row :
 let P:=dP d in let u:=contactHeight (fees o) p in let t:=dbHeight P u in
 RegA P -> spacing P p -> (o=false -> p+6<=PEof P) -> routePaid d r 0 ->
 lin3e38_up.rsOf row=rowList d r 4 -> shortPath d [] row [] (rowIn d r 4) ->
 exists w x,narrowSeed (Pnx P) x /\ overRow d r 0 w (singleton (Pnx P) x) /\
   rowPlan (fees o) P (rowIn d r) 4 5 true t [lvOf P row] false (dvHeight P u) w.
Proof.
 intros P u t R S0 More L D T.
 set (j:=S (Pnx P)). set (z:=priceHeight o j (t-2)).
 assert (Fit:scales3 j (t-2) /\ spacing (Pnx P) z).
 { clear - S0 More. destruct o;[clear More|specialize (More eq_refl)];
   unfold z,j,t,u;cbn [priceHeight fees regularFees irregularFees contactHeight];
   unfold spacing,scales3,dbHeight,lin3e371_end.endHeight,sizeD,z3,PEof,Pnx in *;lia. }
 set (r4:=rowIn d r 4).
 set (a:=shortFee (fees o) j (t-2) (leafReading [d] [row] r4) (leafMass [d] [row] r4)).
 destruct (short_price o d row r4 t R T (proj1 Fit)) as [H Y].
 change (j+3<=z) in H. change (strongPrice z (Z.to_nat a)) in Y.
 set (x:=N.of_nat (Z.to_nat a-2)).
 set (s:=[lvOf P (lin3e281_clear.empty_row d r4 row (Z.to_N a))]).
 assert (E:lin3e570_lift.emptySlots d r 5 x s []).
 { replace x with (Z.to_N a-2)%N by (unfold x;lia).
   apply (short_slots d r 4 row _ (S z) R eq_refl D T).
   - unfold j,Pnx in H. lia.
   - pose proof (proj1 Y). lia. }
 destruct (narrow_gate d r 5 x R L (strong_band _ _ _ (proj2 Fit) ltac:(fold j;lia) Y))
   as (Gate & Seed & _).
 destruct (birth_four (fees o) d r x s false (dvHeight P u) R L Gate (proj1 Seed) E) as (w & V & O).
 exists w,(sentAt d r 5 x). split;[exact Seed|]. split;[exact O|].
 exists false,(dvHeight P u),s. exact (conj (shortAt (fees o) P r4 d [] row [] t eq_refl T (proj1 Fit)) V).
Qed.
End lin3h56_five.

Module lin3h12_join.
Import Znumtheory Zpow_facts lin3e201_law lin3e203_ret lin3e203_parent lin3e213_train lin3e216_room lin3e218_space lin3e532_budget lin3e93_sweep.
Local Open Scope nat_scope.
Lemma ample_room t z g : 20<=t -> sizeV t<=z -> lin3e218_space.ample z g ->
 needed t<=g /\ roomV t g.
Proof.
 intros P Z0 G.
 pose proof (frozen_bound _ P) as F.
 pose proof (compare_p4 (front t) z ltac:(unfold front,sizeV in *;lia)).
 pose proof (compare_p4 (sizeV t) z Z0).
 pose proof (four_pos z). pose proof (four_pos (sizeV t)).
 unfold lin3e218_space.ample in G. unfold frozenLen in F.
 unfold roomV. rewrite lin3h13_start.power_unit. lia.
Qed.
End lin3h12_join.

Module lin3i25_sizes.
Import lin3e20_zone lin3e35_kap lin3e201_apply lin3e217_train lin3e218_return lin3e221_loop lin3e223_place lin3e224_cross lin3e225_path lin3e226_train
 lin3e226_space lin3e233_train lin3e233_mark lin3e240_guard lin3e242_limit lin3e521_scale.
Local Open Scope nat_scope.
Local Notation z3 := lin3e233_train.z3.
Local Notation scales3 := lin3e233_mark.scales3.
Local Notation spacing := lin3e521_scale.spacing.
Local Notation finalSize := lin3e242_limit.finalSize.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation level := lin3e221_loop.level.
Fixpoint rowP (C J:nat) : nat := match J with 0 => C | S i => Pnx (rowP C i) end.
Definition exitOf (C J E:nat) : nat := 3+z3 (S (rowP C J)) (E-2).
Definition touchOf (C J E:nat) : nat := finalSize (PEof (rowP C J)) (E-1).
Fixpoint farE (e C J:nat) : nat :=
 match J with 0 => e | S i => touchOf C i (exitOf C i (farE e C i)) end.
Definition farX (e C J:nat) : nat := exitOf C J (farE e C J).
(* Heights alternate between entry and exit. A whole row adds
   one more to the height than to the price. *)
Lemma farE_balance e C J : 2<=e ->
 e<=farE e C J /\ farE e C J+C=e+rowP C J+J /\
 farX e C J=farE e C J+rowP C J+4 /\ farE e C (S J)=farE e C J+3*rowP C J+9.
Proof.
 intro H. induction J as [|J IH].
 - unfold farX. cbn [farE rowP]. unfold touchOf,exitOf,finalSize,z3,PEof. cbn [rowP]. lia.
 - change (farE e C (S (S J))) with (touchOf C (S J) (exitOf C (S J) (farE e C (S J)))).
   unfold farX,touchOf,exitOf,finalSize,z3,PEof.
   change (rowP C (S J)) with (Pnx (rowP C J)). unfold Pnx. lia.
Qed.
Theorem exit_gap n :
 4*exitSize n+22*P0K (level n)+38=4*Pnx (upperP (level n)).
Proof.
 destruct (lin3e217_train.older_sizes n) as (_ & D & _).
 destruct (lin3e201_apply.sizes n) as (_ & W & _).
 unfold lin3e226_space.exitSize,lin3e226_train.trainExit,lin3e225_path.childP,lin3e224_cross.qHigh,
   lin3e221_loop.level,lin3e223_place.upperP,Pnx,lin3e218_return.depth,PK,lin3e197_dash.wide in *.
 cbv zeta in D. lia.
Qed.
Lemma exit_ten n : 10<=exitSize n.
Proof.
 destruct (lin3e226_space.exit_scale n) as (A & _ & _).
 unfold lin3e226_space.exitSize,lin3e226_train.trainExit. lia.
Qed.
Theorem level_rows n J : let e:=exitSize n in let C:=Pnx (upperP (level n)) in
 J+5<=5*P0K (level n) ->
 spacing (rowP C J) (farX e C J-1) /\
 scales3 (S (rowP C (S J))) (farE e C (S J)-2).
Proof.
 intros e C G. pose proof (exit_gap n) as Gap. pose proof (exit_ten n) as H.
 fold e C in Gap,H.
 pose proof (farE_balance e C J ltac:(lia)).
 change (rowP C (S J)) with (Pnx (rowP C J)). unfold spacing,scales3,PEof,Pnx. lia.
Qed.
End lin3i25_sizes.

Module lin3i25_band.
Import lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3i25_sizes.
Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation level := lin3e221_loop.level.
Definition irrBand (n res:nat) : Prop :=
 farE (exitSize n) (Pnx (upperP (level n))) (level n-4)+3<=res.
End lin3i25_band.

Module lin3i37_row.
Local Notation viable := lin3e664_prefix.viable.
Local Notation rowPrefix := lin3x17_row.rowPrefix.
Theorem rect_viable e W r U : rowPrefix e W r U -> viable e r.
Proof.
 intro R. pose proof R as (D & RA & _ & [Lo _] & _).
 exact (conj D (conj (proj1 RA) (conj (lin3ex6u_c_h50_bridge.rect_capital _ _ _ _ R) Lo))).
Qed.
End lin3i37_row.

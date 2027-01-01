(* One visit of a row: what it asks of the prices, the slot that it leaves, and the balance for the child. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List ZArith Lia.
From L3 Require child_behind_parent mass_growth merge_fee price_charge_at price_register register_jump register_state row_ascent row_gaps row_merge
 row_price_bounds size_costs size_level sweep_tape token_formula token_tests token_window visit_landing pair_turn.
From L3 Require Import row_gaps pair_start child_enter row_table row_visit size_regular size_row token_balance register_size.

Module visit_slot.
Import row_visit child_enter token_balance row_table register_state size_costs.
Local Open Scope Z_scope.
(* The slot of a row: its last gap, a fee and a saved word. *)
Definition slot := (N*option N*option N)%type.
Definition phaseR (v:slot) : nat :=
 (match v with
 | (_,None,None)=>0 | (_,Some _,None)=>1
 | (_,None,Some _)=>2 | (_,Some _,Some _)=>3 end)%nat.
Definition rich P (G:N) := 4096*(p4 P*p4 P)<=Z.of_N G.
Lemma max_width d : 4*dM d<=p4 (dP d).
Proof. unfold dM,dD0. lia. Qed.
Lemma paid_calls d x : x<=dM d -> price_charge_at.callable (dP d) x.
Proof.
 intro H. pose proof (row_table.row_cap d). pose proof (four_pos (dP d)). unfold price_charge_at.callable,price_charge_at.chargeAt. lia.
Qed.
Definition loose P u : lev :=
 ([(6*register_jump.LpN P)%N],Some (Z.to_N (u-tollL P)),None).
Lemma toll_room P : RegSz P -> tollL P+4100<=8*p4 (S P).
Proof.
 intro R. rewrite UK_R by exact R.
 change (S P) with (1+P)%nat. rewrite p4plus. change (p4 1) with 4.
 pose proof (L_A P). pose proof (A_big _ R). lia.
Qed.
End visit_slot.

Module visit_bill.
Import child_behind_parent row_table row_visit visit_slot.
Local Open Scope Z_scope.
(* The budget of a row, for any factor l, offset k and size P: what it is, by what factor the next row's mass is larger, and its range. *)
Lemma third_ff P : FF (2*P+3)=1024*(p4 P*p4 P).
Proof. unfold FF. replace (2*P+3+2)%nat with (5+(P+P))%nat by lia. rewrite !p4plus. reflexivity. Qed.
Local Open Scope nat_scope.
Definition slotTape P (v:slot) T :=
 let '(G,a,b):=v in trailR [G] (tapeA P a (tapeB P b T)).
End visit_bill.

Module visit_step.
Import visit_landing row_visit child_enter merge_fee register_state row_table sweep_tape register_jump price_register row_gaps size_costs mass_growth
 row_price_bounds token_formula size_level pair_turn pair_place size_row visit_slot pair_amount.
Export row_ascent.
Import row_gaps row_merge row_ascent row_price_bounds row_table merge_fee visit_slot row_ascent child_enter.
Local Open Scope Z_scope.
Definition sixGap P := (6*register_jump.LpN P)%N.
Lemma rise_top P r :
 (1<=P)%nat -> 0<=r-tollL P ->
 goesUp P r [] [([sixGap P],Some (Z.to_N (r-tollL P)),None)].
Proof. intros H U R. exact (toll_turn P r R H U). Qed.
Import price_register row_visit row_table visit_bill.
(* A visit asks one thing of the prices of a row, paid or not: the old ones are at most AP, and the new ones land. The size P is any
   regular one, not only that of an entry of the table. *)
Definition shortScan P a b m := size_costs.RegSz P /\ walked P a b 0 m /\ Lands P (b m).
(* The room a slot needs for a visit at the price x. *)
Definition slotRoom P x G (a b:option N) :=
 match a with
 | None=>KR P+tollL P+4<=Z.of_N G
 | Some g=>b=None /\ G=sixGap P /\ price_charge_at.callable P x /\ MRof P x<=Z.of_N g-4
 end.
(* The slot after any visit, from the price x alone. A bare gap is crossed and
   holds a fee. A fee without a word is merged into a word. A fee
   with a word pays for the call above, and one gap comes back. *)
Definition nextSlot P x (v:slot) : slot :=
 let '(G,a,b):=v in
 match a,b with
 | None,_=>(sixGap P,Some (hold P G x),b)
 | Some g,None=>(middleFee P x,None,Some (wordGap P g x))
 | Some g,Some _=>(returnGap P x g,None,None)
 end.
(* A bare gap takes one more marker; a fee gives one up. *)
Definition nextCount m (v:slot) := match v with (_,None,_)=>S m | _=>m end.
(* A row: its saved markers, and its slot. *)
Definition rowWith P rs (v:slot) : lev := let '(G,a,b):=v in lvOf P (rs,G,a,b).
Lemma row_tape P rs v t R : tapeZ P (rowWith P rs v::t) R=trailR (gapsOf P rs) (slotTape P v (tapeZ (Pnx P) t R)).
Proof. destruct v as [[G a] b]. cbn [rowWith slotTape tapeZ lvOf]. apply trailR_app. Qed.
(* The turn at the slot. With room there the last price merges into it, and the slot
   passes to its next phase. At a bare gap the visit saves one more marker first. *)
Theorem slot_turn P x G a b T : size_costs.RegSz P -> Lands P x -> slotRoom P x G a b ->
 turnsTo P x (slotTape P (G,a,b) T)
  (trailR (match a with None=>[Z.to_N (KR P+4-3*x)] | Some _=>[] end) (slotTape P (nextSlot P x (G,a,b)) T)).
Proof.
 intros Reg L Room. pose proof (proj1 L) as X0. pose proof (proj1 Reg) as HP.
 destruct a as [g|];cbn [slotRoom] in Room.
 - destruct Room as (-> & -> & Band & Room).
   exact (merge_turn P x g T (fun X l R c=>merge_full.merges_at P x X l R c Reg L Band) Room).
 - destruct (row_constants.costs_R P Reg) as (_ & U & _). change (0<=tollL P) in U.
   pose proof (row_price_bounds.ceiling P Reg). assert (KR P=3*AP P+6*Z.of_N (LpN P)+26) by reflexivity. pose proof (four_pos P).
   pose proof (pass (P:=P) (g:=G) (A:=(tapeB P b T)) ltac:(lia) L ltac:(lia)) as Mark. apply (passes_turn Mark).
   apply toll_turn;[lia|]. unfold gz. lia.
Qed.
Theorem row_step P a b m G u v z :
 shortScan P a b m -> slotRoom P (b m) G u v ->
 goesUp P (b 0%nat) (rowWith P (map a (seq 0 m)) (G,u,v)::z) (rowWith P (map b (seq 0 (nextCount m (G,u,v)))) (nextSlot P (b m) (G,u,v))::z).
Proof.
 intros (Reg & W & L) Room R. pose proof (proj1 Reg). rewrite !row_tape.
 pose proof (passes_turn (row_passes P a b _ ltac:(lia) m 0 W) (slot_turn P _ G u v (tapeZ (Pnx P) z R) Reg L Room)) as T.
 destruct u as [g|];cbn [nextCount];[exact T|]. unfold gapsOf in *. rewrite seq_S,!map_app,trailR_app. exact T.
Qed.
(* A gap or a fee in front of a word is at least 4^P, and one that will take the word is at least 2100*16^P. A slot with these floors has room for any
   price up to AP that a merge can take, and the next slot has them again. *)
Definition slotFloor P (b:option N) := match b with None=>2100*(p4 P*p4 P) | Some _=>p4 P end.
Definition roomy P (v:slot) := let '(G,a,b):=v in
 match a with None=>slotFloor P b+64*p4 P+4<=Z.of_N G | Some g=>G=sixGap P /\ slotFloor P b<=Z.of_N g end.
Lemma slot_keeps P x G a b : RegA P -> roomy P (G,a,b) -> phaseR (G,a,b)<>3%nat -> 0<=x<=AP P ->
 (a<>None -> price_charge_at.callable P x) -> slotRoom P x G a b /\ roomy P (nextSlot P x (G,a,b)).
Proof.
 intros R H N X Ch. pose proof (proj1 R) as Reg. pose proof (KR_R P Reg) as K. pose proof (UK_R P Reg) as U. pose proof (L_A P). pose proof (A_big P Reg).
 destruct a as [g|];cbn [roomy nextSlot slotRoom] in *.
 - destruct b as [w|];[destruct (N eq_refl)|]. destruct H as (E & F). specialize (Ch ltac:(discriminate)). cbn [roomy nextSlot slotFloor] in *.
   pose proof (merge_cap P x R ltac:(unfold price_charge_at.callable,price_charge_at.chargeAt in Ch;lia)) as M.
   pose proof (row_constants.price_limits P Reg) as O. pose proof (Z.mul_nonneg_nonneg (p4 P) x ltac:(lia) (proj1 X)).
   split;[split;[reflexivity|split;[exact E|split;[exact Ch|lia]]]|unfold middleFee;lia].
 - unfold hold,gz. assert (F:p4 P<=slotFloor P b) by (destruct b;cbn [slotFloor];lia).
   split;[lia|]. split;[reflexivity|lia].
Qed.
(* A word saved from such a fee at any price that a call can have leaves the gap in which the child settles. *)
Lemma word_room P W x : RegA P -> roomy P (sixGap P,Some W,None) -> price_charge_at.callable P x -> childRoom P (wordGap P W x).
Proof.
 intros R (_ & F) X. pose proof (cost_child P R) as C. pose proof (A_big _ (proj1 R)) as A. cbn [slotFloor] in F.
 unfold price_charge_at.callable,price_charge_at.chargeAt in X.
 pose proof (price_charge.bill_below P R x 353 ltac:(lia)) as B. rewrite (proj1 (proj2 (proj2 (proj2 (price_charge.bill_form P R x))))) in B.
 unfold childRoom,thirdGap,wordGap,MRof,Pnx. rewrite (size_row.Tthr_R P (proj1 (proj2 R))). lia.
Qed.
Lemma bare_roomy P G : RegA P -> rich P G -> roomy P (G,None,None).
Proof. intros R H. pose proof (A_big P (proj1 R)). unfold rich in H. cbn [roomy slotFloor]. lia. Qed.
Local Open Scope Z_scope.
(* A child whose value is small enough ends as an odd register in the middle of its range. *)
Lemma child_middle P x g gf : let q:=S (Pnx P) in
 (5<=P)%nat -> 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2) -> 0<=hitValue P x (Z.of_N g) ->
 0<=2*thirdGap P gf<p4 q -> middle q (oddValue (Pnx P) (further P x g gf)).
Proof.
 intros q J D C W. pose proof (child_behind_parent.child_price (2*P+3) (hitValue P x (Z.of_N g))) as E. cbv zeta in E.
 unfold middle,oddValue,further. rewrite size_costs.priceOf_gen. pose proof (size_costs.kapG_le 3 (Pnx P)) as Kp. unfold bill. fold q.
 destruct (child_scale P) as (H & F). fold q in F. rewrite H in E.
 assert (L:(2*S P+2<=q)%nat) by (unfold q,Pnx;lia). pose proof (four_pos (2*S P+2)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 (2*S P+2)) ltac:(lia) D) as T.
 pose proof (Z.mul_nonneg_nonneg (p4 (2*S P+2)) _ ltac:(lia) C) as V.
 assert (Q:(5<=q)%nat) by (unfold q,Pnx;lia). pose proof (row_constants.p4_lin q Q) as X.
 rewrite fourS. assert (Eq:q=S (Pnx P)) by reflexivity. clear - F L T V W Q X E Kp Eq. lia.
Qed.
Local Opaque thirdGap KR row_visit.OGc row_visit.PEc hitValue.
(* The two bounds of the child law on the value that the price x and the gap g leave for the child. *)
Definition slotReady P x g :=
 let y:=hitValue P x (Z.of_N g) in 3<=y /\ 15*y<44*p4 (2*S P+2).
(* What the call at a slot (sixGap P,g,gf) asks of a row, paid or not. The
   child takes the balance `further` and pays the token back. *)
Definition readyRow P a b m g gf := let x:=b m in
 shortScan P a b m /\ price_charge_at.callable P x /\ p4 P<=Z.of_N g /\ slotReady P x g /\ childRoom P gf.
(* The register passes such a row and comes to its child: the last price merges into the call. *)
Theorem ready_child P a b m g gf T : let x:=b m in readyRow P a b m g gf ->
 passesTo P (b 0%nat) (tapeZ P [rowWith P (map a (seq 0 m)) (sixGap P,Some g,Some gf)] T) (gapsOf P (map b (seq 0 m))++[returnGap P x g]) (Pnx P) (further P x g gf) T.
Proof.
 intros x ((Reg & Wk & L) & Band & Hg & (W0 & W1) & U). pose proof (proj1 Reg) as P13. fold x in Band,Hg,W0,W1,U,L.
 rewrite row_tape. refine (passes_app (row_passes P a b _ ltac:(lia) m 0 Wk) (passes_one _ _ _ _ _ _ _ _)).
 change (0+m)%nat with m. fold x. intros X l c C.
 destruct (merge_full.merges_at P x X l _ c Reg L Band C) as (D & Go & M). pose proof (row_constants.p4_lin P ltac:(lia)) as Lin.
 destruct (merge_fee.merged_child P x g D ltac:(lia) M ltac:(unfold PEof;lia) W0 W1 gf (ls l (btoks [X])) T U) as (c1 & Run & Child).
 exists c1. split;[exact (evstep_trans _ _ _ _ Go (progress_evstep _ _ _ Run))|]. pose proof (brings_two Child).
 unfold returnGap. replace (Z.to_N (token P x g)-2+2)%N with (Z.to_N (token P x g)) by lia. exact Child.
Qed.
Local Transparent thirdGap KR row_visit.OGc row_visit.PEc hitValue.
Local Open Scope nat_scope.
Local Opaque lamT kapT PL vL.
Local Open Scope Z_scope.
(* The multiplier of the mass from a row to the row above, for a marker one step before the first price. *)
Definition factor P l := spread l*(muL l^2*pairGain l (p4 P)).
Lemma spread_size l : 2<=l -> 0<=spread l<=32*l^3.
Proof. intro L. unfold spread,muL. nia. Qed.

(* Each factor of the multiplier is below its leading term. *)
Lemma factor_size P l : 2<=l -> 0<factor P l<=2^34*(p4 P)^3*l^11.
Proof.
 intro L. unfold factor,pairGain,adjusted. set (X:=p4 P). assert (H:1<=X) by (pose proof (four_pos P);unfold X;lia).
 pose proof (spread_size l L) as S. assert (S0:0<spread l) by (unfold spread,muL;nia).
 assert (M:5<=muL l<=4*l) by (unfold muL;lia). assert (M2:0<muL l^2<=16*l^2) by (unfold muL;nia).
 assert (A:0<128*X*(l-1)-1<=128*X*l) by (pose proof (Z.mul_le_mono_nonneg_l 2 l X ltac:(lia) L);lia).
 assert (B:0<2048*X^2*(l*muL l-1)-1<=2048*X^2*(4*l^2)).
 { assert (10<=l*muL l<=4*l^2) by nia. assert (1<=X^2) by nia. set (x:=X^2) in *. set (m:=l*muL l) in *.
   pose proof (Z.mul_le_mono_nonneg_l 10 m x ltac:(lia) ltac:(lia)). pose proof (Z.mul_le_mono_nonneg_l m (4*l^2) x ltac:(lia) ltac:(lia)). clearbody x m. lia. }
 split;[repeat apply Z.mul_pos_pos;lia|].
 replace (2^34*X^3*l^11) with (32*l^3*(16*l^2*(32*l^3*(128*X*l)*(2048*X^2*(4*l^2))))) by ring.
 repeat first [lia|apply Z.mul_nonneg_nonneg|apply Z.mul_le_mono_nonneg].
Qed.
Definition base_power ka := 2^pK ka.
Definition root_power ka := p4 (upperP ka).
Lemma base_four ka : p4 (PK ka)=16*base_power ka^4.
Proof. rewrite token_window.width. unfold base_power. ring. Qed.
(* The opening uses the same two factors as a row with multiplier
   256. The remaining token polynomial is (20*x+1)*(480*x^2-1). *)
Definition priceGain ka := 267911425*(1021*pairGain 256 (p4 (PK ka)))*(17*unitK ka).
Theorem root_mass ka i j : (3<=ka)%nat -> expOK i j ->
 vL lam2 (kap2K ka) (balanced ka (remT ka i j))=priceGain ka*Yq ka i j.
Proof.
 intros K E. transitivity (267911425*(1021*pairGain 256 (p4 (PK ka)))*vL 256 (crK ka) (remT ka i j)).
 - exact (link_mass 256 (crK ka) (PK ka) (remT ka i j)).
 - rewrite (token_window.price_mass ka K i j E). unfold priceGain. ring.
Qed.
(* Its leading term, in powers of 2^pK. *)
Definition gainUnit := 1021*267911425^2*(522240*137035776000*163201).
Lemma gain_bounds ka : (3<=ka)%nat -> gainUnit*base_power ka^15<=2*priceGain ka /\ priceGain ka<=gainUnit*base_power ka^15.
Proof.
 intro K. unfold priceGain,pairGain. rewrite base_four. change (spread 256) with 267911425. change (unitK ka) with ((20*base_power ka+1)*(480*base_power ka*base_power ka-1)). set (x:=base_power ka).
 assert (X:2^64<=x) by (unfold x,base_power;apply Z.pow_le_mono_r;pose proof (token_tests.p_big ka K);lia).
 assert (D:163200*x^3<=17*((20*x+1)*(480*x*x-1))<=163201*x^3) by (clear - X;nia).
 assert (P:forall n,0<=n -> 1<=x^n) by (intros n N;pose proof (Z.pow_pos_nonneg x n ltac:(lia) N);lia).
 pose proof (P 3 ltac:(lia)). pose proof (P 4 ltac:(lia)). pose proof (P 8 ltac:(lia)).
 assert (A:522239*x^4<=adjusted (128*(16*x^4)) 256<=522240*x^4) by (unfold adjusted;lia).
 assert (B:137035775999*x^8<=adjusted (2048*(16*x^4)^2) (256*muL 256)<=137035776000*x^8) by (replace ((16*x^4)^2) with (256*x^8) by ring;unfold adjusted,muL;lia).
 replace (x^15) with (x^4*x^8*x^3) by ring. set (a:=adjusted (128*(16*x^4)) 256) in *. set (b:=adjusted (2048*(16*x^4)^2) (256*muL 256)) in *. set (d:=17*((20*x+1)*(480*x*x-1))) in *. clearbody a b d.
 assert (L:522239*x^4*(137035775999*x^8)*(163200*x^3)<=a*b*d) by (repeat first [lia|apply Z.mul_nonneg_nonneg|apply Z.mul_le_mono_nonneg]).
 assert (U:a*b*d<=522240*x^4*(137035776000*x^8)*(163201*x^3)) by (repeat first [lia|apply Z.mul_nonneg_nonneg|apply Z.mul_le_mono_nonneg]).
 assert (N:0<=x^4*x^8*x^3) by (repeat apply Z.mul_nonneg_nonneg;lia). unfold gainUnit. clear - L U N. revert L U N. generalize (x^4) (x^8) (x^3). intros. lia.
Qed.
Definition upMass d := vL (lamNext (dlam d)) (kapLv (dlam d) (dkap d) (dP d)).
Lemma saved_bounds P G a b :
 RegA P -> 0<=a -> 0<=b -> 4*b<=p4 P ->
 Z.of_N G-4096*p4 (P+P)<=thirdGap P (save P G a b)<=Z.of_N G+4*a.
Proof.
 intros R A B U. pose proof (child_cost.parentFee_nonneg (2*P+3)) as I0. pose proof (cost_child P R) as C.
 pose proof (merge_cap P b R ltac:(lia)) as M.
 destruct (costs_positive P (proj1 R)) as [K T].
 pose proof (merge_floor _ _ R B) as V.
 pose proof (four_pos (P+P)) as Pos.
 rewrite p4plus in V,Pos |- *.
 unfold thirdGap,save,wordGap,hold,gz.
 lia.
Qed.
Local Opaque child_behind_parent.childPrice.
(* What a merge charges the gap. A price that has not run out also bounds it from above. *)
Lemma bill_bounds P x g : RegA P -> 2*hitValue P x (Z.of_N g)<=5*p4 (2*S P+2) ->
 3*p4 (Pnx P)+16*Z.of_nat P+47<=bill P x g /\ (0<=hitValue P x (Z.of_N g) -> bill P x g<=8*p4 (S (Pnx P))).
Proof.
 intros R U. pose proof (price_floor P _ R U) as A. pose proof (four_pos (Pnx P)). destruct R as (C & _ & D).
 unfold bill. split;[lia|]. intro L.
 pose proof (child_behind_parent.child_price (2*P+3) (hitValue P x (Z.of_N g))) as Hi. destruct (child_scale P) as (V & W). cbv zeta in Hi. rewrite V in Hi.
 pose proof (Z.mul_nonneg_nonneg _ _ (Z.lt_le_incl _ _ (four_pos (2*S P+2))) L).
 pose proof (row_constants.p4_lin (S (Pnx P)) ltac:(unfold Pnx;lia)) as X.
 unfold Pnx in *. lia.
Qed.
End visit_step.

Module visit_threshold.
Import row_price_bounds mass_growth size_costs row_table size_row row_target visit_step price_register row_gaps row_ascent visit_slot merge_fee
 child_enter register_state.
Local Open Scope Z_scope.
Local Opaque kap2K PL lamT.
Lemma shift_pos l k P : 2<=l -> 0<=k -> RegA P -> 0<kapLv l k P.
Proof.
 intros L C R. assert (4+CONL P=18*Z.of_nat P+17-64*p4 P) by (unfold CONL;lia). pose proof (size_costs.A_big P (proj1 R)).
 unfold kapLv. apply Z.mul_pos_pos;[unfold spread,muL;nia|]. assert (0< -4-CONL P) by lia. nia.
Qed.
Lemma kap_all ka i : (3<=ka)%nat -> 0<kapT ka i.
Proof.
 intro K. induction i as [|i IH].
 - exact (shift_pos 256 _ (size_level.PK ka) ltac:(lia) (size_costs.hcr0_K ka) (regA_PL ka 0 K)).
 - rewrite kapT_S. exact (shift_pos (lamT i) _ _ ltac:(pose proof (lamT_ge i);lia) (Z.lt_le_incl _ _ IH) (regA_PL ka (S i) K)).
Qed.
Lemma tier_ok ka i : (3<=ka)%nat -> LvD (mkLd ka i).
Proof. intro K. exact (conj (regA_PL ka (S i) K) (conj (lamT_ge i) (Z.lt_le_incl _ _ (kap_all ka i K)))). Qed.
(* What a block sends is at least the smallest amount of the next row. The gain is above 128*4^P, twice the constant that is taken off,
   and with a positive offset the mass is positive even at the price 0. *)
Lemma link_floor l k P a : RegA P -> 2<=l -> 0<k -> 0<=a -> 9*Z.of_nat (row_visit.Pnx P)+111<=linkAt l k P a.
Proof.
 intros R L K A. assert (C:4+CONL P=18*Z.of_nat P+17-64*p4 P) by (unfold CONL;lia). pose proof (size_costs.A_big P (proj1 R)) as X.
 assert (M:1<=vL l k a) by (unfold vL;nia). unfold linkAt,row_visit.Pnx.
 assert (F:1<=child_behind_parent.FF (2*P+3)) by (pose proof (four_pos (2*P+3+2));unfold child_behind_parent.FF;lia).
 set (f:=child_behind_parent.FF _) in *. set (x:=128*p4 P) in *. assert (Hx:128<=x) by lia.
 assert (G:x<=linkGain x f l).
 { unfold linkGain. cbv zeta. assert (Hm:5<=muL l /\ muL l=4*l-3) by (unfold muL;lia). assert (S:1<=spread l) by (unfold spread;nia).
   set (m:=muL l) in *. set (s:=spread l) in *. clearbody x f m s. clear C X K M A.
   assert (B:x<=x*(l*m-1)-(4*l+1)) by nia. assert (D:m*x<=m*(x*(l*m-1)-(4*l+1))) by (apply Z.mul_le_mono_nonneg_l;lia).
   set (d:=m*(x*(l*m-1)-(4*l+1))) in *. clearbody d. assert (0<=x*m) by nia. assert (E:x<=2*f*d-x*m+4) by nia. set (e:=2*f*d-x*m+4) in *. clearbody e. nia. }
 assert (H:x<=linkGain x f l*vL l k a) by nia. lia.
Qed.
(* The offset of the root has the order of X = 4^P, where the first amount has that of X^4. *)
Lemma kap_size ka : (3<=ka)%nat -> 0<=kap2K ka<=2^46*p4 (size_level.PK ka).
Proof.
 intro K. split;[exact (Z.lt_le_incl _ _ (kap_all ka 0 K))|]. assert (F:CONL (size_level.PK ka)=18*Z.of_nat (size_level.PK ka)+13-64*p4 (size_level.PK ka)) by reflexivity.
 assert (C:2^size_level.pK ka<=p4 (size_level.PK ka) /\ p4 ka<=p4 (size_level.PK ka)).
 { unfold size_level.pK. rewrite ?p4_eq. split;[rewrite token_tests.pow4_2 by lia|];apply Z.pow_le_mono_r;try lia;unfold size_level.PK,size_level.P0K,size_level.lK;pose proof (size_level.LpN_lin (ka-1));lia. }
 change (kap2K ka) with (kapLv 256 (size_costs.crK ka) (size_level.PK ka)). unfold kapLv. change (spread 256) with 267911425. rewrite F. unfold size_costs.crK. lia.
Qed.
Definition row_scale ka i := lamT i * p4 (PL ka (S i)).
Lemma scale_pos ka i : 0<row_scale ka i.
Proof. unfold row_scale. apply Z.mul_pos_pos;[pose proof (lamT_ge i);lia|apply four_pos]. Qed.
Local Opaque KR.
Lemma save_exact P G a b :
 RegA P -> rich P G -> 0<=a -> b<=11*p4 P ->
 Z.of_N (save P G a b)=Z.of_N G-8+4*a-KR P-tollL P-MRof P b.
Proof.
 intros R H A U. pose proof (child_enter.merge_cap P b R U) as M. pose proof (register_size.four_pos P).
 pose proof (child_enter.merge_cap P 0 R ltac:(lia)) as M0. pose proof (pair_amount.merge_floor P 0 R (Z.le_refl _)).
 unfold rich in H.
 pose proof (register_size.four_pos (P+P)). unfold save,wordGap,hold,gz. rewrite !Z2N.id by lia. lia.
Qed.
(* What a block sends up, for any growth l and shift k and from its first price a alone: the merge at d returns the gap G,
   the next block saves a word in it, and its merge at the price reG c' passes the rest on. *)
Theorem block_sends P l k a g g' : let b:=reG l k a in let c:=scG l k b in let d:=reG l k c in
 let a':=scG l k d in let b':=reG l k a' in let c':=scG l k b' in let G:=returnGap P d g in
 Z.of_N g=hitCost P b c -> Z.of_N g'=hitCost P b' c' -> RegA P -> rich P G -> 0<=a' -> b'<=11*p4 P ->
 further P (reG l k c') g' (save P G a' b')=linkAt l k P a.
Proof.
 intros b c d a' b' c' G E E' R Rich A B.
 pose proof (child_behind_parent.child_price (2*P+3) (hitValue P d (Z.of_N g))) as Y. pose proof (child_behind_parent.child_price (2*P+3) (hitValue P (reG l k c') (Z.of_N g'))) as Z. cbv zeta in Y,Z.
 pose proof (save_exact P G a' b' R Rich A B) as S.
 assert (H:Z.of_N G=token P d g-2) by (assert (0<p4 P*p4 P) by (pose proof (four_pos P);nia);unfold rich,G,returnGap in *;lia).
 clearbody G. unfold token,child_behind_parent.childToken in H. unfold further,thirdGap,bill. rewrite S,H. set (q:=child_behind_parent.childPrice (2*P+3) (hitValue P d (Z.of_N g))) in *. set (q':=child_behind_parent.childPrice (2*P+3) (hitValue P (reG l k c') (Z.of_N g'))) in *. clearbody q q'.
 unfold hitValue in *. rewrite E in Y |- *. rewrite E' in Z.
 unfold hitCost,MRof,mergeValue,PEof in *. unfold linkAt,OGc in *. destruct R as (C & Q & D).
 (* The constants of the merges and of the child add up to the constant of the row. *)
 set (e:=240*(4*p4 P-1-3*Z.of_N (register_jump.LpN P))+(300*Z.of_nat P+1020-15*(word_cell_count.Tthr (PEof P)+4*Z.of_nat (PEof P)+10)-15*child_cost.parentFee (2*P+3)
  +30*Z.of_N (register_jump.LpN (Datatypes.S (2*P+3))))+(960*Z.of_N (register_jump.LpN P)-30*KR P-30*tollL P-360*Z.of_nat P-240)).
 assert (E0:e=0).
 { unfold e. rewrite (fee_R P Q D),(Tthr_R P Q),(KR_R P C),(UK_R P C). replace (2*P+4)%nat with (Datatypes.S (2*P+3)) by lia.
   rewrite word_block.LpN_S. pose proof (L_A P). unfold Pnx,PEof. lia. }
 match goal with |- ?l = ?r => match type of Y with ?x = ?y => match type of Z with ?u = ?v => enough (T:15*(l-r)=x-y-(u-v)+e) by (clear - T Y Z E0;lia) end end end.
 unfold e,PEof,c',b',a',d,c,b,linkGain,CONL,vL,reG,scG,spread,muL. replace (Z.of_nat (2*P+4)) with (2*Z.of_nat P+4) by lia. ring.
Qed.
End visit_threshold.

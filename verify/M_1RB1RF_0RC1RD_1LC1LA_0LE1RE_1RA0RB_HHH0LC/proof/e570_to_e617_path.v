(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e221_to_e613_wide e224_to_e483_uniform e229_to_e302_slope e229_to_e549_four
 e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_i25_sizes e27_to_e38_up e313_to_e593_input e343_to_e695_law e39_to_w08_pow
 e437_to_e566_core e491_to_e706_join e499_to_e512_hit e522_to_e566_weight.
From L3 Require lin3e564_receipt lin3e582_flow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e570_lift.
Import lin3e551_read lin3e570_row.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e39_inst.lam3
 lin3e39_inst.kap3K lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token
 lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e257_exit.exitR.
Definition emptySlots d r h G z t :=
 present d r h z /\ visible z=(h/2,G,None,None) /\ tl z=t.
End lin3e570_lift.

Module lin3e570_chain.
Import lin3e565_seed lin3e566_stream lin3e570_lift.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e39_inst.lam3
 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT lin3e271_full.train_cost lin3e288_reserve.save
 lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e257_exit.exitR.
Definition overRow d r h z t :=
 emptySlots d r (thirdDate h) (rowGap d r h) z t.
End lin3e570_chain.

Module lin3e571_last.
Import Individual62 lin3e20_zone lin3e564_receipt.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Definition lastPrice p (z:list lev) :=
 exists t w,z=t++[w] /\ priceField p [w].
Lemma price_tail p z :
 lastPrice p z -> List.tl z<>[] -> lastPrice p (List.tl z).
Proof.
 intros ([|a t] & w & -> & B) H;[contradiction|].
 exists t,w. exact (conj eq_refl B).
Qed.
Lemma price_single p z :
 lastPrice p z -> List.tl z=[] -> priceField p z.
Proof.
 intros ([|a t] & w & -> & B) H;[exact B|].
 change (t++[w]=[]) in H. apply app_eq_nil in H. destruct H as [_ E]. discriminate.
Qed.
End lin3e571_last.

Module lin3e583_pass.
Import lin3e20_zone lin3e230_cost lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e525_tick lin3e526_scan lin3e551_read lin3e558_quiet
 lin3e558_chain lin3e274_return lin3e582_tick lin3e582_route lin3e582_flow lin3e552_scan lin3e565_pass lin3e561_cash.
Fixpoint routeActions P (f:nat->Z) u q a p z b e w : Prop :=
 match q with
 | 0=>a=b /\ p=e /\ z=w
 | S l=>exists h i v, routeAt P (f u) a p z h i v /\
      routeActions P f (S u) l h i v b e w
 end.
Lemma route_join P f u q n a p z d g v b e w :
 routeActions P f u q a p z d g v -> routeActions P f (u+q) n d g v b e w ->
 routeActions P f u (q+n) a p z b e w.
Proof.
 revert u a p z. induction q as [|q IH];intros u a p z T Y.
 - destruct T as (-> & -> & ->). rewrite Nat.add_0_r in Y. exact Y.
 - destruct T as (c & i & t & V & R).
   exists c,i,t. split;[exact V|]. apply (IH (S u) c i t R).
   replace (S u+q) with (u+S q) by lia. exact Y.
Qed.
Lemma route_include P f u q a p z b e w :
 rowActions P f u q a p z b e w -> routeActions P f u q a p z b e w.
Proof.
 revert u a p z. induction q as [|q IH];intros u a p z A;[exact A|].
 destruct A as (c & i & t & V & R).
 exists c,i,t. exact (conj (include_action _ _ _ _ _ _ _ _ V) (IH _ _ _ _ R)).
Qed.
Lemma row_transfer d r rs x g gf a p t b e v :
 let P:=dP d in RegA P -> scanned d r rs -> lastPaid P r rs=x ->
 (4100<=g)%N -> route P x g -> (0<=thirdGap P gf)%Z ->
 routeAt (Pnx P) (further P x g gf) a p t b e v ->
 exists w m,routeAt P r a p (lvOf P (rs,sixGap P,Some g,Some gf)::t) b e w /\
 stocked P (dM d) w /\ visible w=(m,returnGap P x g,None,None) /\ tl w=v /\
 observed P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) w.
Proof.
 intros P R B <- F L A V.
 pose proof (max_width d (proj1 (proj1 B))) as M.
 pose proof (credited _ _ _ (proj1 B)) as J.
 pose proof (return_reserve P (dM d) (lastPaid P r rs) g R M J (proj1 (proj2 L))) as Z0.
 assert (D:reserved d (lastPaid P r rs) g gf) by exact (conj L (conj A Z0)).
 exists (lvOf P (afterCarry P r rs g)::v). eexists.
 split;[exact (transfer_route d r rs g gf a p t b e v B F D V)|].
 split;[exact (route_stock d r rs g gf v D)|].
 unfold afterCarry. rewrite visible_row. split;[reflexivity|]. split;[reflexivity|].
 eapply keeping;[reflexivity|exact (proj1 B)].
Qed.
End lin3e583_pass.

Module lin3e583_lift.
Import lin3e20_zone lin3e230_cost lin3e41_tow lin3e42_fast lin3e558_quiet lin3e570_row lin3e570_quiet lin3e570_slots lin3e570_lift lin3e582_route
 lin3e582_flow lin3e583_pass.
Definition routeGate d r h G :=
 (forall u,h<=u<h+4 -> rowFund d r u) /\
 route (dP d) (rowPrice d r (h+3)) (feeAt d r h) /\
 (0<=thirdGap (dP d) (savedAt d r h G))%Z.
Theorem route_four_detail d r h G z a p t b e v :
 RegA (dP d) -> h mod 4=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAt (Pnx (dP d)) (sentAt d r h G) a p t b e v ->
 exists w s,routeActions (dP d) (rowIn d r) h 3 a p z a p s /\
   routeAt (dP d) (rowIn d r (h+3)) a p s b e w /\ tl w=v /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (row_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (C:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 destruct (row_transfer d _ _ _ _ _ a p t b e v R Q (proj1 (price_position d r (h+3) M))
    C L B V) as (w & m & U & K & P & X & O1).
 rewrite <-Z0 in U,O1. exists w,s.
 split;[exact (route_include _ _ _ _ _ _ _ _ _ _ W)|]. split;[exact U|]. split;[exact X|].
 replace (h+4) with (S (h+3)) by lia.
 pose proof (hold_row _ _ _ _ _ M J O1 K) as I0.
 exact (conj I0 (conj (row_clock _ _ _ _ _ I0 (ex_intro _ m P)) X)).
Qed.
Theorem route_four d r h G z a p t b e v :
 RegA (dP d) -> h mod 4=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 routeAt (Pnx (dP d)) (sentAt d r h G) a p t b e v ->
 exists w,routeActions (dP d) (rowIn d r) h 4 a p z b e w /\
   emptySlots d r (h+4) (keptAt d r h) w v.
Proof.
 intros R H F E V. destruct (route_four_detail _ _ _ _ _ _ _ _ _ _ _ R H F E V) as (w & s & A & B & T & L).
 exists w. split;[|exact L].
 apply (route_join _ _ h 3 1 _ _ _ a p s _ _ _ A).
 exists b,e,w. split;[exact B|]. repeat split;reflexivity.
Qed.
End lin3e583_lift.

Module lin3e583_block.
Import lin3e41_tow lin3e42_fast lin3e288_class lin3e288_reserve lin3e566_weight lin3e566_stream lin3e570_row lin3e570_slots lin3e570_ready
 lin3e570_block lin3e566_core lin3e582_route lin3e583_lift lin3e549_fee.
Definition routePaid d r h :=
 (forall u,localDate h<=u<localDate h+4 -> rowFund d r u) /\
 route (dP d) (rowPrice d r (localDate h+3)) (feeAt d r (localDate h)).
Lemma route_lv d r h : routePaid d r h -> LvD d.
Proof.
 intros [F _]. exact (proj1 (proj1 (F (localDate h) ltac:(lia)))).
Qed.
Lemma route_prices d r h :
 routePaid d r h -> payable4 d (rowCore d r h).
Proof.
 intro A. destruct (row_diagonal d r h (proj1 (proj2 (route_lv _ _ _ A)))) as (B & C & D & E).
 destruct A as [F _]. unfold payable4. cbv zeta. rewrite <-B,<-C,<-D,<-E.
 exact (conj (proj1 (price_bounds d r (localDate h) (F (localDate h) ltac:(lia))))
   (conj (price_bounds d r (S (localDate h)) (F (S (localDate h)) ltac:(lia)))
   (conj (proj1 (price_bounds d r (S (S (localDate h))) (F (S (S (localDate h))) ltac:(lia))))
         (proj1 (price_bounds d r (localDate h+3) (F (localDate h+3) ltac:(lia))))))).
Qed.
Lemma route_rich d r h :
 RegA (dP d) -> routePaid d r h -> rich (dP d) (rowGap d r h).
Proof.
 intros R A. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ A))).
 destruct A as [F (_ & U & _)]. apply rich_return;[exact R| |exact U].
 exact (proj1 (price_bounds d r (localDate h+3) (F (localDate h+3) ltac:(lia)))).
Qed.
Lemma route_ready d r h :
 RegA (dP d) -> routePaid d r h -> routePaid d r (S h) -> rowReady d r h.
Proof.
 intros R A B. pose proof (route_lv _ _ _ A) as D.
 split;[exact D|]. split;[exact R|]. split;[exact (route_prices _ _ _ A)|].
 rewrite <-step_core by exact (proj1 (proj2 D)).
 exact (conj (route_prices _ _ _ B) (route_rich _ _ _ R A)).
Qed.
Lemma route_gate d r h :
 RegA (dP d) -> routePaid d r h -> routePaid d r (S h) ->
 routeGate d r (localDate (S h)) (rowGap d r h).
Proof.
 intros R A [F L]. split;[exact F|]. split;[exact L|].
 apply rich_gap;[exact R|exact (route_rich _ _ _ R A)| |].
 - exact (proj1 (price_bounds d r (localDate (S h)) (F (localDate (S h)) ltac:(lia)))).
 - pose proof (proj2 (price_bounds d r (S (localDate (S h))) (F (S (localDate (S h))) ltac:(lia)))).
   pose proof (max_width _ (route_lv _ _ _ A)). lia.
Qed.
Local Opaque lin3e271_full.train_cost save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill toRow.
Local Strategy -100 [rowSend].
Lemma route_sent d r h :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 sentAt d r (localDate (S h)) (rowGap d r h)=childClock d r h.
Proof.
 intros R A. rewrite sent_gap by exact (proj1 (proj2 (route_lv _ _ _ (A h ltac:(lia))))).
 apply stream_law. intros i I. exact (route_ready _ _ _ R (A i ltac:(lia)) (A (S i) ltac:(lia))).
Qed.
End lin3e583_block.

Module lin3e583_chain.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e566_stream lin3e570_row lin3e570_ready lin3e570_block lin3e570_chain lin3e571_last
 lin3e566_core lin3e582_flow lin3e583_pass lin3e583_lift lin3e583_block.
Lemma route_one d r h z t a p b e v :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 overRow d r h z t ->
 routeAt (Pnx (dP d)) (childClock d r h) a p t b e v ->
 exists w,routeActions (dP d) (rowIn d r) (thirdDate h) 4 a p z b e w /\
    overRow d r (S h) w v.
Proof.
 intros R F T V. unfold overRow in *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia))))).
 exact (route_four d r (localDate (S h)) (rowGap d r h) z a p t b e v R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V).
Qed.
Theorem route_chain d r h q z t a p b e v :
 RegA (dP d) -> (forall i,i<=h+q -> routePaid d r i) ->
 overRow d r h z t ->
 routeActions (Pnx (dP d)) (childClock d r) h q a p t b e v ->
 exists w,routeActions (dP d) (rowIn d r) (thirdDate h) (4*q) a p z b e w /\
    overRow d r (h+q) w v.
Proof.
 intro R. revert h z t a p. induction q as [|q IH];intros h z t a p F T V.
 - destruct V as (-> & -> & ->). rewrite Nat.add_0_r. exists z. split;[repeat split;reflexivity|exact T].
 - destruct V as (c & j & u & W & A).
   destruct (route_one d r h z t a p c j u R (fun i H=>F i ltac:(lia)) T W) as (s & Y & L).
   destruct (IH (S h) s u c j (fun i H=>F i ltac:(lia)) L A) as (w & J & B).
   exists w. replace (h+S q) with (S h+q) by lia. split;[|exact B].
   replace (4*S q) with (4+4*q) by lia. apply (route_join _ _ _ 4 (4*q) _ _ _ c j s _ _ _ Y).
   replace (thirdDate h+4) with (thirdDate (S h)) by (unfold thirdDate;lia). exact J.
Qed.
Lemma upper_receipt d r h z p t e v :
 RegA (dP d) -> (forall l,l<=S h -> routePaid d r l) -> overRow d r h z t ->
 routeAt (Pnx (dP d)) (childClock d r h) true p t false e v ->
 exists s w,routeActions (dP d) (rowIn d r) (thirdDate h) 3 true p z true p s /\
   routeAt (dP d) (rowIn d r (thirdDate h+3)) true p s false e w /\ List.tl w=v.
Proof.
 intros R F T V. unfold overRow in T.
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 destruct (route_four_detail d r (localDate (S h)) (rowGap d r h) z true p t false e v R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V) as (w & s & A & B & E & _).
 exists s,w. auto.
Qed.
Definition routeCovered P f i N h a p z :=
 forall q j t e w, h+q<N -> e+3<=i ->
   routeActions P f h q a p z true j t ->
   routeAt P (f (h+q)) true j t false e w ->
   w<>[] -> lastPrice e w.
Lemma route_next P f i N h a p z q b e w :
 routeCovered P f i N h a p z -> routeActions P f h q a p z b e w ->
 routeCovered P f i N (h+q) b e w.
Proof.
 intros C V m j t g s H B T W U.
 apply (C (q+m) j t g s);[lia|exact B| |rewrite Nat.add_assoc;exact W|exact U].
 exact (route_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ V T).
Qed.
Theorem route_child d r i N M h a p z t :
 RegA (dP d) -> thirdDate M<=N -> (forall l,l<=M -> routePaid d r l) ->
 overRow d r h z t -> routeCovered (dP d) (rowIn d r) i N (thirdDate h) a p z ->
 routeCovered (Pnx (dP d)) (childClock d r) i M h a p t.
Proof.
 intros R H F T C q j u e w L Cap U V W.
 destruct (route_chain d r h q z t a p true j u R (fun l B=>F l ltac:(lia)) T U) as (s & B & D).
 destruct (upper_receipt d r (h+q) s j u e w R (fun l J=>F l ltac:(lia)) D V) as (v & y & A & Y & E).
 pose proof (route_next _ _ _ _ _ _ _ _ _ _ _ _ C B) as Z0.
 replace (thirdDate h+4*q) with (thirdDate (h+q)) in Z0 by (unfold thirdDate;lia).
 rewrite <-E in W |- *. apply price_tail;[|exact W].
 exact (Z0 3 j v e y ltac:(unfold thirdDate in *;lia) Cap A Y
    ltac:(intro Q;rewrite Q in W;contradiction)).
Qed.
End lin3e583_chain.

Module lin3e617_path.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_row lin3e570_ready lin3e570_chain lin3e583_pass lin3e583_block lin3e583_chain.
Definition chain := list (ldat*Z).
Fixpoint clockAt (ds:chain) j :=
 match ds with []=>j | _::xs=>thirdDate (clockAt xs j) end.
Fixpoint ticks (ds:chain) (q:nat) :=
 match ds with []=>q | _::xs=>4*ticks xs q end.
Fixpoint due (ds:chain) j : Prop :=
 match ds with
 | []=>True
 | (d,r)::xs=> (forall i,i<=clockAt xs j -> routePaid d r i) /\ due xs j
 end.
Inductive callers : chain -> nat -> (nat->Z) -> list lev ->
                    nat -> (nat->Z) -> nat -> list lev -> Prop :=
| noCaller P f j t : callers [] P f t P f j t
| oneCaller d r xs z w C g j t :
 RegA (dP d) -> overRow d r (clockAt xs j) z w ->
 callers xs (Pnx (dP d)) (childClock d r) w C g j t ->
 callers ((d,r)::xs) (dP d) (rowIn d r) z C g j t.
Lemma clock_ticks ds j q : clockAt ds (j+q)=clockAt ds j+ticks ds q.
Proof.
 induction ds as [|a s IH];[reflexivity|].
 cbn [clockAt ticks]. rewrite IH. unfold thirdDate. lia.
Qed.
Theorem calls_continue ds P f z C g j t :
 callers ds P f z C g j t -> forall q a p b e v,
 due ds (j+q) -> routeActions C g j q a p t b e v ->
 exists w,routeActions P f (clockAt ds j) (ticks ds q) a p z b e w /\
     callers ds P f w C g (j+q) v.
Proof.
 intro A. induction A as [P f j t|d r xs z w C g j t R O X IH];intros q a p b e v D U.
 - exists v. split;[exact U|constructor].
 - destruct D as [L B]. rewrite clock_ticks in L.
   destruct (IH q a p b e v B U) as (w1 & T & Y).
   destruct (route_chain _ _ _ _ _ _ _ _ _ _ _ R L O T) as (s & Run & End).
   exists s. split;[exact Run|]. apply (oneCaller d r xs s w1 _ _ _ _ R);[rewrite clock_ticks;exact End|exact Y].
Qed.
End lin3e617_path.

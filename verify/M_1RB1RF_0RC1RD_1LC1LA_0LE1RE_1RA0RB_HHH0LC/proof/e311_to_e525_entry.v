(* 37 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand e107_to_e472_return e112_to_e216_room e136_to_e608_balance e137_to_e293_walk
 e17_to_e54_endl e197_to_e356_size e206_to_e482_bill e206_to_e618_low e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit
 e227_to_e373_lift e22_to_e57_ev e237_to_xx0_contact e27_to_e38_up e305_to_e311_small e306_to_e534_residue e33_to_e108_tow e37_to_e127_toti e38_to_e38_fin
 e39_to_e311_floor e39_to_w48_pow e488_to_e607_rise e494_to_h10_route e495_to_e498_short e516_to_e581_gate e53_to_e231_rear e59_to_f07_parent e74_to_e96_ind
 e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi r2_to_r6_sym.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e525_plan.
Local Open Scope nat_scope.
Lemma amount_at ka Q :
 @lin3h15_e504_hist.due false ka Q=lin3e227_relay.balanceAt ka (20+8*Q) (3+2*Q).
Proof. exact (@lin3h15_e525_plan.amount_at false ka Q). Qed.
End lin3e525_plan.

Module lin3e491_instances.
Import Individual62 lin3e96_ind lin3e476_step lin3e25_body lin3e472_return lin3e59_chain lin3e91_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma right_finite bare q : Fin (right_at bare q).
Proof.
 destruct bare;unfold right_at.
 - destruct ic.
   + generalize (lin3e51_wake.dts (S q)). intro l. induction l as [|h l IH];cbn [lin3d25_train.trainR].
     * apply (Fin_app lin3e50_btrain.Db). exact (Fin_den []).
     * apply Fin_app. apply Fin_pow. exact IH.
   + unfold frozen_tail. apply lin3e59_chain.Fin_fzB. apply (Fin_app [S1]). exact (Fin_den []).
 - cbn [farS]. apply Fin_app. apply Fin_pow. exact (lin3e91_sweep.Fin_XO _).
Qed.
End Far.
End lin3e491_instances.

Module lin3e610_shift.
Import lin3w_wipe lin3r_rules lin3r_round lin3e9_inv lin3e9_ret lin3e20_zone lin3e223_place lin3e224_rear lin3e20_asc lin3c3_marker lin3e221_loop
 lin3e526_path lin3e36_res lin3e368_origin lin3e373_lift lin3e610_place lin3h05_origin lin3h07_shift lin3e93_sweep lin3e213_train lin3e228_loop lin3e369_depth.
Local Open Scope nat_scope.
Theorem shift_roomO o n Q s m Bs ts r Rt z :
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 roomAtO o n Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAtO o n Rt (S Q) z dst.
Proof.
 intros ka b u [Count M] C G V Gap.
 refine (shift_budgetO o n Q s m Bs ts r Rt z _ C G V Gap).
 destruct (lt_dec Q (first_dateO o ka)) as [Early|Late].
 - left. split;[|exact Early]. unfold first_dateO in Early.
   pose proof (Nat.Div0.mul_div_le (2*origin o+(ka-12)) 8). destruct o;cbn [origin] in *;lia.
 - right. assert (L:first_dateO o ka<=Q) by lia.
   pose proof (conj (current_rangeO o ka Q L) (conj (le_n 2) M)) as W.
   pose proof (window_both ka o _ _ _ 2 (shift_index o ka Q L) (index_line o Q) W) as F.
   pose proof (window_checks ka (indexO o Q) (countO o Q) 2 ltac:(unfold ka,level;lia) W) as Ch.
   pose proof (proj1 (Ch 1 ltac:(lia))) as A.
   replace (countO o Q+2*1) with u in A by (unfold u;lia).
   exact (conj (conj Count (conj F (proj1 (Ch 2 ltac:(lia))))) A).
Qed.
Lemma token_height p y : (p4 (S p)<=Z.of_nat y)%Z -> 2<=y.
Proof. rewrite fourS. pose proof (four_pos p). lia. Qed.

Theorem shift_tokenO o n Q s m Bs y r Rt z :
 let ka:=level n in
 roomAtO o n Q -> carryData ka (indexO o Q+8) (S (S (countO o Q))) s m ->
 ge2 Bs -> 2<=y ->
 gapsR Bs ([S0]^^(y-2) *> mk6 *> r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Q) (btoks Bs)) [2;y] [Tp] r -[tm]->+ dst /\
 freeAtO o n Rt (S Q) z dst.
Proof.
 intros ka Room Data Ge Y Gap.
 rewrite <-(proj1 (token_front y Bs _ r)).
 apply (shift_roomO o n Q s m (N.of_nat y::Bs) [Tp] r Rt z Room Data
   ltac:(constructor;[lia|exact Ge]) eq_refl).
 rewrite (proj2 (token_front y Bs 0inf r)). exact Gap.
Qed.
End lin3e610_shift.

Module lin3e525_relay.
Import lin3e30_carry lin3r_rules lin3e223_place lin3e502_date lin3e221_loop lin3e137_cnt lin3e224_class lin3h05_origin lin3e224_margin lin3e224_rear
 lin3e20_asc lin3e9_inv lin3e9_ret lin3e20_zone lin3r_round lin3b2_rle lin3e103_asc lin3e526_path lin3e610_shift.
Local Open Scope nat_scope.
Definition roomAt n Q :=
 2*(18+4*S Q)<=cntA (S n) false /\
 margin (level n) (20+8*Q+8*2) (3+2*Q+2*2).
Lemma current_range ka Q : first_date ka<=Q ->
 largeExp ka (20+8*Q) (3+2*Q).
Proof. rewrite correct_date. unfold largeExp. lia. Qed.
Lemma walk_shift o n R Q z c T post :
 let k:=level n in freeAtO o n R Q z c -> (forall X G, AscW (upperP k) X (atDateO o k Q) G z R (Z.to_N X) post T) ->
 (forall s x Bs ts r, carryData k (indexO o Q+8) (S (S (countO o Q))) s x -> lin3e20_asc.ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
  gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s x-2)) *> denZ (upperP k) post T ->
  exists dst, lin3w_wipe.CHr (ls (freeLeftO o n Q) (btoks Bs)) [] ts r -[tm]->+ dst /\ freeAtO o n T (S Q) post dst) ->
 exists dst,c -[tm]->+ dst /\ freeAtO o n T (S Q) post dst.
Proof.
 intros k H W Shift.
 destruct (open_upO _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDateO in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W (lin3e526_path.freeLeftO o n Q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 destruct (Shift s x Bs (repeat Tp (S (N.to_nat (b-2)))) _ C Ge eq_refl Gap) as (last & Move & F).
 exists last. split;[|exact F]. refine (progress_trans _ _ _ _ Run _).
 unfold Walk. unfold lin3w_wipe.CHr in Move.
 pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as U.
 rewrite app_nil_r in U. rewrite U in Move.
 replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Move.
Qed.
Theorem free_stepO o n R Q z z' c :
 let ka:=level n in roomAtO o n Q ->
 freeAtO o n R Q z c ->
 (forall X, AscV (upperP ka) X (atDateO o ka Q) z (Z.to_N X) z') ->
 exists dst, c -[tm]->+ dst /\ freeAtO o n R (S Q) z' dst.
Proof.
 intros ka M H T.
 apply (walk_shift o n R Q z c R z' H (fun X G=>ascV_W _ _ _ _ _ _ (T X) G R)).
 intros s x Bs ts r C G V Gap.
 exact (shift_roomO o n Q s x Bs ts r R z' M C G V Gap).
Qed.
End lin3e525_relay.

Module lin3h15_e525_depth.
Import lin3e223_place lin3e227_relay lin3e525_tick lin3h15_base.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque balanceAt.
Section Line.
Context {LINE_ : Line}.
Fixpoint bills ka Q q z z' : Prop :=
 match q with
 | O=>z=z'
 | S p=>exists t, goesUp (upperP ka) (balanceAt ka (20-3*lineOg+8*Q) (3-lineOg+2*Q)) z t /\
                   bills ka (S Q) p t z'
 end.
End Line.
End lin3h15_e525_depth.

Module lin3e525_depth.
Import lin3e525_relay lin3e224_margin lin3e221_next.
Local Open Scope nat_scope.
Notation bills := (@lin3h15_e525_depth.bills false).
Lemma earlier_room n Q J : Q<=J -> roomAt n J -> roomAt n Q.
Proof. unfold roomAt,margin,smallIndex. lia. Qed.
End lin3e525_depth.

Module lin3e526_join.
Import lin3e529_install lin3r_rules lin3e221_loop lin3e224_rear lin3e227_relay lin3e526_stop lin3e526_path lin3e223_place lin3e41_tow lin3h05_origin.
Local Open Scope nat_scope.
Definition atShortO o n R Q ds ss dst :=
 let ka:=level n in let i:=indexO o Q in let t:=countO o Q in
 exists u x, carryData ka (i+8) (S (S t)) u x /\
 stopped_rows ds ss (balanceAt ka i t) u x (freeLeftO o n Q) R dst.
Definition atShort := atShortO false.
Theorem path_stopO o n R Q d ds row t c :
 let ka:=level n in
 dP d=upperP ka ->
 shortPath d ds row t (atDateO o ka Q) ->
 freeAtO o n R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst, c -[tm]->+ dst /\ atShortO o n R Q (d::ds) (row::t) dst.
Proof.
 intros ka E H F.
 destruct (open_upO _ _ _ _ _ _ F) as (u & x & Y & A & B & C & ->).
 pose proof (shortPath_sound _ _ _ _ _ H) as Run. unfold run_rows in Run.
 rewrite E in Run.
 destruct (Run u x Y B C (freeLeftO o n Q) R) as (dst & P & D).
 exists dst. split;[exact P|exists u,x;auto].
Qed.
End lin3e526_join.

Module lin3e529_join.
Import lin3e41_tow lin3e223_place lin3e227_relay lin3e279_rows lin3e281_clear lin3e203_ret lin3e366_train lin3e371_row lin3e25_body lin3e221_loop
 lin3e233_mark lin3e525_bridge lin3e525_relay lin3r_rules lin3b2_rle lin3c3_marker lin3e529_rows lin3e529_send lin3e610_shift lin3e526_join lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque balanceAt p4 quote.
Definition newRows ds ss r e :=
 zoneT ds (cleared ds ss r (Z.to_N (fst (quote ds ss r e)))) [].
Definition replaced ds ss r e h rear R :=
 let z:=sizeD (child_size ds) (e-2) in let cost:=snd (quote ds ss r e) in
 mk6 *> end_train z (Z.to_nat (Z.of_nat h-cost)) rear=den R 0inf.
Definition fundedResult ds ss r e :=
 let z:=sizeD (child_size ds) (e-2) in let pr:=quote ds ss r e in
 (p4 (S z)<=fst pr /\ 0<=snd pr<=power z)%Z.
Theorem restore_all n R Q ds ss e h rear c :
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 let r:=balanceAt ka i t in let z:=sizeD (child_size ds) (e-2) in
 roomAt n Q -> scales3 (child_size ds) (e-2) ->
 stored e h rear R -> Fin rear -> (2*power z<=Z.of_nat h)%Z ->
 atShort n R Q ds ss c ->
 fundedResult ds ss r e /\
 exists dst T, c -[tm]->+ dst /\ replaced ds ss r e h rear T /\
 freeAt n T (S Q) (newRows ds ss r e) dst.
Proof.
 intros ka i t r z D Scale Store Tail Budget (s & m & C & Bs & Ge & (Mid & Hold) & Gap).
 destruct (exact_back _ _ _ _ _ _ _ _ _ Scale Store Budget Mid Hold)
   as (v & f & Bill & Run).
 change (paidOut z h (quote ds ss r e) v f) in Bill. destruct Bill as (Lo & Val & Cost & Paid).
 fold z in Lo,Cost,Run. split;[unfold fundedResult;fold z;rewrite <-Val;auto|].
 assert (F:Fin (mk6 *> end_train z f rear)).
 { unfold end_train. apply Fin_app. apply Fin_pow. apply Fin_trainR.
   apply Fin_app. apply Fin_pow. exact Tail. }
 destruct F as (T & E). pose proof (token_height z v Lo) as Min.
 specialize (Gap (v-2) T (upperP ka)). rewrite Nat.sub_add,<-E in Gap by exact Min.
 destruct (shift_tokenO false n Q s m Bs v _ T _ D C Ge Min Gap) as (dst & Path & Out).
 exists dst,T. split;[exact (evstep_progress_trans _ _ _ _ Run Path)|].
 split.
 - unfold replaced. fold z. rewrite <-Paid,Nat2Z.id. exact E.
 - unfold newRows. rewrite <-Val. replace (Z.to_N (Z.of_nat v)) with (N.of_nat v) by lia.
   exact Out.
Qed.
End lin3e529_join.

Module lin3e532_budget.
Import lin3e279_rows lin3e203_ret lin3e366_train lin3e216_room lin3e529_rows lin3e529_join lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 quote.
Definition creditAt i z f := (3*p4 i-2*power z<=Z.of_nat f)%Z.
Lemma growth z w : z<w -> (4*power z<=power w)%Z.
Proof.
 intro H. unfold power. rewrite <-!p4_eq,<-fourS. apply compare_p4. lia.
Qed.
Theorem spend i z w f :
 z<w -> w+3<=i -> creditAt i z f ->
 (2*power w<=Z.of_nat f)%Z /\
 forall g, (Z.of_nat f-power w<=Z.of_nat g)%Z -> creditAt i w g.
Proof.
 intros L A C. unfold creditAt in *.
 pose proof (growth _ _ L). pose proof (four_pos (z+3)).
 pose proof (compare_p4 _ _ A). unfold power in *. rewrite <-!p4_eq in *. split;[lia|intros;lia].
Qed.
Theorem credit_back i z e ds ss r f :
 z<sizeD (child_size ds) (e-2) ->
 creditAt i z f -> fundedResult ds ss r e ->
 let cost:=snd (quote ds ss r e) in
 creditAt i (sizeD (child_size ds) (e-2)) (Z.to_nat (Z.of_nat f-cost)).
Proof.
 intros H C (_ & _ & U) cost.
 unfold creditAt in *. pose proof (growth _ _ H).
 pose proof (four_pos (z+3)). unfold power in *. rewrite <-!p4_eq in *.
 pose proof (Z2Nat.id (Z.of_nat f-cost)). fold cost in U. lia.
Qed.
End lin3e532_budget.

Module lin3e520_gaps.
Import lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition fresh y : list lev := [([N.of_nat (y-2)],None,None)].
End lin3e520_gaps.

Module lin3e539_unwind.
Import Individual62 lin3r_round lin3b2_rle lin3s3_ret lin3e9_inv lin3e9_ret lin3e20_zone lin3e34_tr lin3e41_tow lin3e223_place lin3e257_budget
 lin3e258_forecast lin3e280_gap lin3e281_clear lin3e20_asc lin3e537_drive lin3e520_gaps lin3e306_contact.
Local Open Scope nat_scope.
Fixpoint refill ds ss r y : list lev :=
 match ds,ss with
 | d::t,s::z=>lvOf (dP d) (empty_row d r s (coin d r s))::
    refill t z (forecast d r (brief s)) y
 | _,_=>fresh y
 end.
Lemma refill_step d ds r rs G g gf ss y R P :
 let s:lst:=(rs,G,Some g,Some gf) in
 runsZ P (refill (d::ds) (s::ss) r y) R=
 restored (dP d) r rs (coin d r s) (runsZ (Pnx P) (refill ds ss (forecast d r (brief s)) y) R).
Proof. reflexivity. Qed.
Local Opaque coin forecast.
Theorem unwind_contact ds ss r s n l Rt dst C x v :
 pending ds ss r s n l Rt dst C x v ->
 exists Bs, ge2 Bs /\ contact_at C x v (ls l (btoks Bs)) (den Rt 0inf) dst /\
 forall y R P, gapsR Bs ([S0]^^(y-2) *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *> denZ P (refill ds ss r y) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l T.
 - destruct ss;[|contradiction]. destruct T as (_ & E).
   exists [bigToken s n]. split.
   + unfold ge2. constructor;[unfold bigToken;lia|constructor].
   + split;[exact E|]. intros y R P.
     pose proof (restore_row C r [] s n [bigToken s n] (N.of_nat y) R eq_refl) as A.
     replace (N.to_nat (N.of_nat y-2)) with (y-2) in A by lia.
     unfold restored in A. replace (N.of_nat y-2)%N with (N.of_nat (y-2)) in A by lia.
     exact A.
 - destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
   destruct T as (Bs & u & m & X & Y & M & T).
   set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' u m (ls l (btoks Bs)) T) as (Us & Ge & E & A).
   exists (Us++Bs). split;[apply Forall_app;exact (conj Ge Y)|].
   split.
   + rewrite btoks_app,ls_app3. exact E.
   + intros y R P. rewrite lin3e9_ret.gapsR_app,(A y R (Pnx P)).
     unfold denZ,row. rewrite refill_step,(child_coin d r rs G g gf u m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (runsZ (Pnx P) (refill t z r' y) R) X).
Qed.
End lin3e539_unwind.

Module lin3e602_drive.
Import lin3b2_rle lin3c3_marker lin3e203_ret lin3e359_return lin3e476_step lin3e532_budget lin3e525_bridge lin3e371_end lin3e213_train lin3e214_end.
Local Open Scope nat_scope.
Lemma fresh_mod q p d :
 (exitCost (endHeight q p) (endValue q p d) mod 4=0)%Z.
Proof. unfold exitCost,endValue,dvValue. rewrite fourS. lia. Qed.
Lemma gap_mod g f cost :
 (Z.of_nat g=Z.of_nat f-cost)%Z -> (cost mod 4=0)%Z -> g mod 4=f mod 4.
Proof. intros H C. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod. lia. Qed.
Section Far. Context {ic:lin3e476_step.Far}.
Definition measured n bare j f Q (db:bool) p z c :=
 creditAt (reserve_at bare j) p f /\
 exists R,mk6 *> (if db then trainE p f (right_at bare j)
                 else end_train p f (right_at bare j))=den R 0inf /\ freeAt n R Q z c.
End Far.
End lin3e602_drive.

Module lin3e540_touch.
Import lin3e9_inv lin3e20_zone lin3e41_tow lin3e223_place lin3e227_relay lin3e203_ret lin3e359_return lin3e371_row lin3e221_loop lin3e525_relay lin3e526_path
 lin3r_rules lin3r_round lin3b2_rle lin3c3_marker lin3e476_step lin3e491_instances lin3e371_end lin3e532_budget lin3e306_descend lin3e306_contact
 lin3e299_loose lin3e539_limit lin3e539_unwind lin3e521_scale lin3e306_gap lin3e610_shift lin3e93_sweep lin3e240_guard lin3e537_drive
 lin3e602_drive.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque balanceAt btoks p4.
Section Far. Context {ic:lin3e476_step.Far}.
Definition atDate ka Q := balanceAt ka (20+8*Q) (3+2*Q).
(* The date from a drive to a contact up to the next room; the train carries its own witnesses. *)
Theorem marked_drive n Q ds ss C x v c p bare j f :
 let i:=reserve_at bare j in
 let ka:=level n in let r:=atDate ka Q in let e:=dbHeight C p in
 roomAt n Q -> spacing C p -> e+3<=i ->
 drives (upperP ka) ds ss r C x v ->
 measured n bare j f Q false p (zoneT ds ss [loose C v]) c ->
 exists b dst,b<=f /\ b mod 4=f mod 4 /\ c -[tm]->+ dst /\
 measured n bare j b (S Q) true e (refill ds ss r (Z.to_nat (reward C p x v))) dst.
Proof.
 intros i ka r e Reset Space Budget D0 (Money & R & Eq & F).
 change (mk6 *> end_train p f (right_at bare j)=den R 0inf) in Eq.
 destruct (free_up _ _ _ _ _ F) as (s & m & Y0 & Data & A & B & ->).
 destruct (D0 s m Y0 A B (freeLeft n Q) R)
   as (mid & Move & H).
 destruct (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H) as (Bs & Ge & (Band & Ready) & Gap).
 rewrite <-Eq in Ready.
 pose proof (db_scale _ _ Space) as Size.
 destruct Space as (L & U).
 assert (D:p<e) by (unfold e;unfold PEof in *;clear - Size U;lia).
 destruct (spend i p e f D Budget Money) as (Room & Pay).
 set (h:=lin3e306_descend.left_gap C v).
 destruct (train_stop (PEof C) p (lin3e306_gap.deficit C x h) (contact_mass C x h)
   (ls (freeLeft n Q) (btoks Bs)) f (right_at bare j) L ltac:(clear - U;lia)
   Band Ready ltac:(change (power e<=Z.of_nat f)%Z;clear - Room;lia))
   as (y & b & (Big & Token & (Balance & Cap) & Cost) & Run).
 destruct (store_train e b (right_at bare j) y (right_finite bare j)) as (T & Store & _).
 specialize (Gap y T (upperP ka)). unfold stored in Store. rewrite <-Store in Gap.
 change (p4 (S e)<=Z.of_nat y)%Z in Big.
 destruct (shift_tokenO false n Q s m Bs y (trainE e b (right_at bare j)) T _ Reset Data Ge (token_height e y Big) Gap)
   as (dst & Path & Out).
 exists b,dst. split;[clear - Cap;lia|].
 split;[exact (gap_mod _ _ _ Cost (fresh_mod _ _ _))|]. split.
 - exact (progress_trans _ _ _ _ Move (evstep_progress_trans _ _ _ _ Run Path)).
 - split;[exact (Pay b Balance)|]. exists T. split;[exact Store|].
   change (Z.of_nat y=reward C p x v) in Token. rewrite <-Token,Nat2Z.id. exact Out.
Qed.
End Far.
End lin3e540_touch.

Module lin3e544_head.
Import lin3e34_tr lin3e41_tow lin3e223_place lin3e9_unit lin3e504_class lin3e505_clock lin3e525_tick lin3e259_index lin3e11_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque KR.
Definition solid P := Forall (fun x=>(4100<=KR P+4-3*x)%Z).
Lemma budget_solid f r rs :
 budgeted f r rs -> solid (dP f) rs /\ solid (dP f) (newL (dP f) r rs).
Proof.
 intros [(_ & _ & _ & _ & _ & H & _) [_ [B C]]].
 split;unfold solid;rewrite Forall_forall in *.
 - intros x T. apply H. exact (B x T).
 - intros x T. apply H. exact (proj1 (C x T)).
Qed.
End lin3e544_head.

Module lin3e546_gate.
Notation rootLimit := (@lin3h17_e546_gate.rootLimit false).
Notation limit_iff := (@lin3h17_e546_gate.limit_iff false).
End lin3e546_gate.

Module lin3e547_product.
Import lin3e38_fin lin3e259_index lin3e27_geo lin3e38_k2 lin3e504_hist lin3e546_gate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3h15_e504_hist.due kap2K.
Definition startMass ka := vL lam2 (kap2K ka) (due ka 0).
Notation limitMass := lin3h17_e546_gate.limitMass.
Notation increase := lin3h17_e546_gate.increase.
Theorem full_limit ka Q :
 rootLimit ka Q <-> increase Q*startMass ka<=limitMass ka.
Proof. reflexivity. Qed.
End lin3e547_product.

Module lin3e547_amount.
Import lin3e227_relay lin3e525_plan lin3e38_sz lin3e309_factors lin3e83_law lin3e134_tok lin3e38_l1c lin3e224_balance
 lin3e224_class lin3e224_guard lin3e92_inv lin3e547_product.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma root_units ka : root_power ka=2^32*base_power ka^16.
Proof. unfold root_power. rewrite raised_power,base_four. ring. Qed.
Lemma start_band ka : (4<=ka)%nat ->
 let y:=Yq ka 20 5 in let x:=base_power ka in
 cL20*4096*y*x^16<=startMass ka*x<=cM10*cT10*4096*y*x^16.
Proof.
 intros K y x. assert (E:expOK 20 5) by (unfold expOK;lia).
 assert (P:0<y) by (apply lin3e92_inv.Yq_pos;auto;lia).
 assert (X:0<x) by (unfold x,base_power;apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (S:startMass ka=priceGain ka*y).
 { unfold startMass,priceGain,y. rewrite amount_at. unfold balanceAt.
   change (20+8*0)%nat with 20%nat. change (2+(3+2*0))%nat with 5%nat.
   rewrite factor_balance,(vv_tok ka ltac:(lia) 20 5 ltac:(lia) E). ring. }
 rewrite S. pose proof (price_bounds ka ltac:(lia)) as B. fold x in B.
 replace (cL20*4096*y*x^16) with (cL20*4096*x^15*(y*x)) by ring.
 replace (cM10*cT10*4096*y*x^16) with (cM10*cT10*4096*x^15*(y*x)) by ring.
 rewrite <-(Z.mul_assoc (priceGain ka) y x). split;apply Z.mul_le_mono_nonneg_r;[nia|lia|nia|lia].
Qed.
Lemma firstY ka :
 2^(2*Z.of_nat ka+94)<=Yq ka 20 5<=2^(2*Z.of_nat ka+98).
Proof.
 unfold Yq,cqK,uK. rewrite !p2_pow,lin3e134_tok.pow4_2 by lia.
 change (Z.of_nat (5-2)) with 3. change (Z.of_nat 20) with 20.
 rewrite !Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 2 (2*Z.of_nat ka) ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3e547_amount.

Module lin3e547_rate.
Import lin3e27_geo.
Local Open Scope Z_scope.

(* Measure both root prices and turn charges in units of 1/2000
   of a bit. A product adds the two intervals, and a nonnegative
   power multiplies both endpoints by its exponent. *)
Definition band x a b :=
 0<=a<=b /\ 0<=x /\ 2^a<=x^2000<=2^b.
Lemma band_mul x a b y c d :
 band x a b -> band y c d -> band (x*y) (a+c) (b+d).
Proof.
 intros ([A B] & X & L & U) ([C D] & Y & M & V).
 split;[lia|]. split;[apply Z.mul_nonneg_nonneg;assumption|].
 rewrite Z.pow_mul_l,!Z.pow_add_r by lia.
 split;apply Z.mul_le_mono_nonneg;try assumption;apply Z.pow_nonneg;lia.
Qed.
Lemma band_pow x a b n :
 band x a b -> 0<=n -> band (x^n) (a*n) (b*n).
Proof.
 intros ([A B] & X & L & U) N. split;[nia|]. split;[apply Z.pow_nonneg;lia|].
 rewrite <-Z.pow_mul_r,(Z.mul_comm n 2000),!Z.pow_mul_r by lia.
 split;apply Z.pow_le_mono_l;split;try assumption;apply Z.pow_nonneg;lia.
Qed.
(* Group 125 visits. Both multipliers give at least 23/24
   of the next power of two. In sixteen groups this loses
   less than a bit since 2 * 23^16 > 24^16. *)
Lemma band_test x a : 0<=x -> 1<=a ->
 ((23*2^a<=?24*x^125) && (x^125<=?2^a))=true ->
 band x (a*16-1) (a*16).
Proof.
 intros X A T. split;[clear - A;lia|]. split;[exact X|].
 rewrite Bool.andb_true_iff,!Z.leb_le in T. destruct T as [L U].
 assert (Y:0<=2^a) by (apply Z.pow_nonneg;lia).
 pose proof (Z.pow_le_mono_l _ _ 16 (conj (Z.mul_nonneg_nonneg 23 _ ltac:(lia) Y) L)) as K.
 rewrite !Z.pow_mul_l,<-!Z.pow_mul_r in K by (clear - A;lia).
 split.
 - replace (2^(a*16)) with (2*2^(a*16-1)) in K by
     (rewrite <-Z.pow_succ_r by (clear - A;lia);f_equal;clear - A;lia).
   change (125*16) with 2000 in K. clear - K.
   pose proof (Z.pow_nonneg 2 (a*16-1) ltac:(lia)) as N.
   revert K N. generalize (x^2000),(2^(a*16-1)). intros. lia.
 - rewrite Z.pow_mul_r by (clear - A;lia).
   change 2000 with (125*16). rewrite Z.pow_mul_r by (clear;lia).
   apply Z.pow_le_mono_l;split;[apply Z.pow_nonneg;lia|exact U].
Qed.
Lemma plain : band lam2 71983 71984.
Proof. apply (band_test lam2 4499);[discriminate|discriminate|vm_compute;reflexivity]. Qed.
Lemma marked : band (muL lam2) 75983 75984.
Proof. apply (band_test (muL lam2) 4749);[discriminate|discriminate|vm_compute;reflexivity]. Qed.
Lemma band_of x a b :
 0<=a<=b -> 2^a<=x<=2^b -> band x (2000*a) (2000*b).
Proof.
 intros H [L U]. assert (N:0<=2^a) by (apply Z.pow_nonneg;lia).
 split;[lia|]. split;[lia|].
 rewrite (Z.mul_comm 2000 a),(Z.mul_comm 2000 b),!Z.pow_mul_r by lia.
 split;apply Z.pow_le_mono_l;lia.
Qed.
Lemma band_cut x a b p :
 band x a b -> 0<=p -> if x<?2^p then a<2000*p else 2000*p<=b.
Proof.
 intros ([A B] & X & L & U) P. rewrite Z.mul_comm.
 destruct (Z.ltb_spec x (2^p)) as [E|E].
 - apply (Z.pow_lt_mono_r_iff 2);[lia|lia|].
   rewrite Z.pow_mul_r by lia. refine (Z.le_lt_trans _ _ _ L _).
   apply Z.pow_lt_mono_l;lia.
 - apply (Z.pow_le_mono_r_iff 2);[lia|lia|].
   rewrite Z.pow_mul_r by lia. refine (Z.le_trans _ _ _ _ U).
   apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact E].
Qed.
End lin3e547_rate.

Module lin3e547_unit.
Import lin3e27_geo lin3e309_factors lin3e83_law lin3e547_product lin3e547_amount lin3e547_rate lin3e259_index.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque startMass.
Lemma initial_ratio ka : (4<=ka)%nat ->
 let X:=root_power ka in let B:=base_power ka in
 0<X /\ 0<B /\ 0<startMass ka /\
 2^(201+2*Z.of_nat ka)*X<=startMass ka*B<=2^(206+2*Z.of_nat ka)*X.
Proof.
 intros K X B. assert (U:0<X) by (unfold X,root_power;apply Z.pow_pos_nonneg;lia).
 assert (V:0<B) by (unfold B,base_power,pK;apply Z.pow_pos_nonneg;lia).
 pose proof (start_band ka K) as [L H]. fold B in L,H.
 pose proof (firstY ka) as Y.
 assert (A:2^(201+2*Z.of_nat ka)*2^32<=cL20*4096*Yq ka 20 5 /\
   cM10*cT10*4096*Yq ka 20 5<=2^(206+2*Z.of_nat ka)*2^32).
 { rewrite !Z.pow_add_r in Y |- * by lia. unfold cL20,cLow,cM10,cT10. lia. }
 assert (Z0:0<=B^16) by (apply Z.pow_nonneg;lia).
 split;[exact U|]. split;[exact V|].
 unfold X in U |- *. rewrite (root_units ka) in U |- *. fold B in U |- *. rewrite !Z.mul_assoc.
 destruct A as [D E]. apply (Z.mul_le_mono_nonneg_r _ _ _ Z0) in D,E.
 pose proof (Z.pow_pos_nonneg 2 (201+2*Z.of_nat ka) ltac:(lia) ltac:(lia)). nia.
Qed.
End lin3e547_unit.

Module lin3e549_error.
Import lin3e41_tow lin3e288_reserve lin3e42_fast lin3e27_geo lin3e39_link lin3e39_inst lin3e549_fee lin3e302_pure lin3e549_weight.
Local Open Scope Z_scope.
Definition projected d x := factor (dP d) (dlam d)*vL (dlam d) (dkap d) x.
Definition cycleReady d x G := LvD d /\ RegA (dP d) /\
 payable4 d x /\ payable4 d (nextCore d x) /\ rich (dP d) G.
Local Opaque factor fromRow toRow nextCore.
Lemma ordinary_mass d x G :
 cycleReady d x G -> Z.of_N G=fromRow d x-2 ->
 upMass d (toRow d (nextCore d x) G)=projected d x.
Proof.
 intros (D & R & A & B & T) E.
 apply (pass_mass d x (Z.of_N G)).
 - exact (proj1 (proj2 D)).
 - pose proof (fromRow_exact d x D A). lia.
 - exact (toRow_exact _ _ _ D R B T).
Qed.
Definition sendNext d := scG (lamNext (dlam d)) (kapLv (dlam d) (dkap d) (dP d)).
Local Transparent nextCore.
End lin3e549_error.

Module lin3e549_field.
Import lin3e530_ledger lin3e549_four lin3e41_tow lin3e288_reserve lin3e549_fee lin3e257_forget.
Local Open Scope Z_scope.
Definition cycleCore d := passAt (dlam d) (dkap d).
Definition paidGap d x := (Z.to_N (fromRow d x)-2)%N.
Lemma restored_token d x :
 rich (dP d) (paidGap d x) -> Z.of_N (paidGap d x)=fromRow d x-2.
Proof.
 unfold rich,paidGap. pose proof (lin3e213_train.four_pos (dP d)) as B.
 lia.
Qed.
End lin3e549_field.

Module lin3e546_cut.
Local Open Scope nat_scope.
Notation prior_limit := (@lin3h17_e546_cut.prior_limit false).
End lin3e546_cut.

Module lin3e549_bounds.
Import lin3e530_ledger lin3e27_geo lin3e38_k2 lin3e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque kap2K lin3h15_e504_hist.due.
Notation starting_at := (@lin3h15_e504_hist.starting_at false).
Notation dated_bounds := (@lin3h17_e549_bounds.dated_bounds false).
Definition core0 ka u := passAt lam2 (kap2K ka) (due ka 0) (4*u+3) (2*u+1).
Definition callDate u := 4*S (S u)+3.
End lin3e549_bounds.

Module lin3e549_second.
Import lin3e27_geo lin3e549_fee lin3e302_pure lin3e257_measured lin3e223_place lin3e549_bounds lin3e547_product.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition normalGap ka u := fromRow (lowD ka 3) (core0 ka u)-2.
Definition basePrice ka :=
 factor (upperP ka) lam2*(muL lam2*(lam2^2*startMass ka)).
Lemma mass_powers l u :
 muL l^Z.of_nat (2*u+1)*l^Z.of_nat (4*u+3-(2*u+1))=
 lamNext l^Z.of_nat u*(muL l*l^2).
Proof.
 replace (4*u+3-(2*u+1))%nat with (2*u+2)%nat by lia.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul.
 change (Z.of_nat 1) with 1. change (Z.of_nat 2) with 2.
 rewrite !Z.pow_add_r by lia. unfold lamNext.
 rewrite <-Z.pow_mul_r,Z.pow_mul_l by lia. rewrite Z.pow_1_r. ring.
Qed.
End lin3e549_second.

Module lin3e549_curve.
Import lin3e27_geo lin3e39_inst lin3e549_second lin3e547_unit lin3e302_positive.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma base_positive ka : (4<=ka)%nat -> 0<basePrice ka.
Proof.
 intro K. unfold basePrice.
 pose proof (proj1 (proj2 (proj2 (initial_ratio ka K)))) as B.
 apply Z.mul_pos_pos;[apply factor_pos;unfold lam2;lia|].
 apply Z.mul_pos_pos;[unfold muL,lam2;lia|]. apply Z.mul_pos_pos;[unfold lam2;lia|exact B].
Qed.
End lin3e549_curve.

Module lin3e551_read.
Import lin3e288_reserve lin3e525_tick lin3e11_inv lin3e34_tr lin3e257_budget lin3e257_forget lin3e504_hist lin3e504_update lin3e505_pay lin3e38_fin
 lin3e223_place lin3e504_band lin3e525_plan lin3e20_zone lin3e544_head lin3e505_step lin3e505_clock lin3e540_touch.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition visible (z:list lev) : fields :=
 match z with
 | (gs,a,b)::_ => (length gs-1,last gs 0%N,a,b)
 | [] => (0,0%N,None,None)
 end.
Lemma visible_row P rs G a b t :
 visible (lvOf P (rs,G,a,b)::t)=(length rs,G,a,b).
Proof.
 cbn [visible lvOf]. rewrite app_length,last_last. unfold gapsOf.
 rewrite map_length. cbn [length]. rewrite Nat.add_sub. reflexivity.
Qed.
End lin3e551_read.

Module lin3e558_quiet.
Import lin3e41_tow lin3e525_tick lin3e257_budget lin3e41_cyc lin3e551_read lin3e503_direct lin3e34_tr lin3e525_raw lin3e257_forget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid.
Definition pocket P M (v:fields) :=
 let '(_,G,a,b):=v in lin3e34_tr.GI P M ([],G,a,b).
Definition stocked P M z := pocket P M (visible z).
Lemma read_stock P M rs G a b t :
 stocked P M (lvOf P (rs,G,a,b)::t) <-> lin3e34_tr.GI P M (rs,G,a,b).
Proof. unfold stocked. rewrite visible_row. destruct a,b;reflexivity. Qed.
Lemma give_stock P M s t :
 lin3e34_tr.GI P M s -> stocked P M (lvOf P s::t).
Proof. destruct s as [[[rs G] a] b]. apply read_stock. Qed.
End lin3e558_quiet.

Module lin3e506_start.
Import lin3e257_budget lin3e366_join lin3e371_drain lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition initialFields j : fields := (0,N.of_nat (j-2),None,None).
Definition reserve ka j :=
 let e:=throughD ka (depthD ka) in
 (p4 (S e)<=Z.of_nat j<=16*p4 e)%Z.
End lin3e506_start.

Module lin3h16_e526_test.
Import lin3e255_tick lin3h15_base lin3h15_e505_step lin3h16_e512_hit lin3h16_e513_seed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Notation descriptor := root.
Section Line.
Context {LINE_ : Line}.
Definition requestRow ka j := frame ka 3 (firstRow ka j).
End Line.
End lin3h16_e526_test.

Module lin3e526_test.
Local Open Scope nat_scope.
Notation descriptor := lin3e255_tick.root.
Notation requestRow := (@lin3h16_e526_test.requestRow false).
End lin3e526_test.

Module lin3e547_bounds.
Import lin3e38_fin lin3e27_geo lin3e38_k2 lin3e504_band lin3e546_gate lin3e309_factors lin3e83_law lin3e547_product lin3e547_rate lin3e42_fast
 lin3e547_unit lin3e305_room lin3e259_index.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K.
Lemma tiny_pad n : (32<=n)%nat -> 2^20*(12*Z.of_nat n+20)<=4^Z.of_nat n.
Proof.
 intro H. induction H as [|n H IH];[vm_compute;discriminate|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma ceiling_bounds ka : (4<=ka)%nat ->
 0<=4*kap2K ka<=root_power ka /\
 68317413375*(2^20-1)*root_power ka<=2^22*limitMass ka<2^56*root_power ka.
Proof.
 intro K. destruct (initial_ratio ka K) as (X & V & S & _ & U).
 assert (P:4*2^(206+2*Z.of_nat ka)<=base_power ka).
 { change 4 with (2^2). rewrite <-Z.pow_add_r by lia. unfold base_power.
   apply Z.pow_le_mono_r;[lia|]. pose proof (lin3e92_crossz.pK_big ka ltac:(lia)). lia. }
 assert (Small:4*startMass ka<=root_power ka) by nia.
 pose proof (proj1 (proj1 (regA_PL ka 1 ltac:(lia)))) as W.
 change (976<=lin3e223_place.upperP ka)%nat in W.
 pose proof (tiny_pad (lin3e223_place.upperP ka) ltac:(lia)) as Pad.
 pose proof (kap_all ka 0 ltac:(lia)) as B. change (0<=kap2K ka) in B.
 assert (E:M2K ka=(root_power ka-D02K ka)/4) by reflexivity.
 assert (D:16<=D02K ka) by (unfold D02K;lia).
 pose proof (proj1 (due_band ka 0 K ltac:(lia))) as T. unfold lo2K in T.
 unfold limitMass,startMass,vL,lam2 in Small|- *. rewrite E.
 unfold D02K,root_power,lin3e223_place.upperP in *. lia.
Qed.
Local Opaque increase startMass limitMass root_power.
(* Reduce either outcome of the root's test to the same power
   comparison as for the turn charge. *)
Theorem root_bits k Q : (4<=k)%nat ->
 (rootLimit k Q -> 73983*Z.of_nat Q+2000*(2*Z.of_nat k+167)<2000*pK k) /\
 (~rootLimit k Q -> 2000*pK k<=73984*Z.of_nat Q+2000*(2*Z.of_nat k+174)).
Proof.
 intro K. destruct (initial_ratio k K) as (X & B & S & L & H).
 set (a:=2*Z.of_nat k+167). set (b:=2*Z.of_nat k+173).
 assert (T:0<=a<=b) by (unfold a,b;lia).
 replace (201+2*Z.of_nat k) with (a+34) in L by (unfold a;lia).
 replace (206+2*Z.of_nat k) with (b+33) in H by (unfold b;lia).
 rewrite Z.pow_add_r in L,H by lia.
 pose proof (Z.pow_pos_nonneg 2 a ltac:(lia) ltac:(lia)).
 pose proof (Z.pow_le_mono_r 2 a b ltac:(lia) ltac:(lia)).
 assert (Bounds:2^a*limitMass k<startMass k*base_power k<=2^b*limitMass k).
 { pose proof (proj2 (ceiling_bounds k K)). nia. }
 set (m:=markerAt 2 Q).
 assert (M:(m<=Q /\ Q<=2*m<=Q+1)%nat).
 { unfold m,markerAt. pose proof (Nat.div_mod (Q+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia)). lia. }
 pose proof (band_mul _ _ _ _ _ _
   (band_pow _ _ _ (Z.of_nat m) marked ltac:(lia))
   (band_pow _ _ _ (Z.of_nat (Q-m)) plain ltac:(lia))) as R.
 change (muL lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)) with (increase Q) in R.
 pose proof (proj1 (proj2 R)).
 (* For an accepted date the lower multiplier suffices, and for a
    rejected date the upper multiplier suffices. *)
 assert (Test:exists f,2^a<=f<=2^b /\ (rootLimit k Q <-> increase Q*f<base_power k)).
 { clear M R. destruct (Z_le_gt_dec (increase Q*startMass k) (limitMass k)).
   - exists (2^a). split;[lia|]. rewrite full_limit. split;[|lia]. intro Z. apply (Z.mul_lt_mono_pos_r _ _ _ S). nia.
   - exists (2^b). split;[lia|]. rewrite full_limit. split;[lia|]. intro Z. exfalso.
     assert (base_power k*limitMass k<base_power k*(increase Q*startMass k)) by nia. nia. }
 destruct Test as (f & F & E).
 pose proof (band_cut _ _ _ (pK k)
   (band_mul _ _ _ _ _ _ R (band_of _ _ _ T F)) ltac:(unfold pK;lia)) as D.
 fold (base_power k) in D. rewrite E. unfold a,b in D.
 clear - D M. destruct (Z.ltb_spec (increase Q*f) (base_power k));lia.
Qed.
Theorem safe_date k Q :
 (4<=k)%nat -> 37*Z.of_nat Q+2*Z.of_nat k+177<=pK k -> rootLimit k Q.
Proof.
 intros K H. pose proof (proj2 (root_bits k Q K)) as R. rewrite full_limit in R|-*. lia.
Qed.
End lin3e547_bounds.

Module lin3e550_early.
Import lin3e27_geo lin3e39_inst lin3e20_zone lin3e223_place lin3e302_pure lin3e304_many lin3e547_product lin3e549_second
 lin3e83_law lin3e549_curve lin3e547_unit lin3e305_transfer lin3e305_room lin3e309_factors
 lin3e302_positive.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque startMass factor.
(* At row two the factors depending on the root width cancel.
   The remaining coefficient is bounded by the common opening law. *)
Lemma entry_band k : (4<=k)%nat ->
 2^(574+2*Z.of_nat k)*row_scale k 1 <= basePrice k*base_power k <=
 2^(581+2*Z.of_nat k)*row_scale k 1.
Proof.
 intro K. destruct (initial_ratio k K) as (X & B & V & L & R).
 change (row_scale k 1) with (lam3*4^Z.of_nat (Pnx (upperP k))).
 rewrite quartic_size. fold (root_power k). set (x:=root_power k) in *.
 set (F:=factor (upperP k) lam2*(muL lam2*lam2^2)).
 replace (basePrice k*base_power k) with (F*(startMass k*base_power k)) by (unfold F,basePrice;ring).
 set (A:=lam3*(2^16*x^3)).
 assert (N:0<=A) by (unfold A;repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;first [lia|vm_compute;discriminate]).
 assert (Range:2^373*A<=F<=2^375*A).
 { pose proof (opening_band (upperP k) lam2 ltac:(unfold lam2;lia)) as H.
   change (3*(2^16*x^3*muL lam2^3*lam3^2)<=factor (upperP k) lam2<=8*(2^16*x^3*muL lam2^3*lam3^2)) in H.
   assert (D:0<=x^3) by (apply Z.pow_nonneg;lia).
   unfold F,A. change lam3 with (lamNext lam2) in H |- *.
   unfold lamNext,muL,lam2 in H |- *. lia. }
 replace (lam3*(2^16*x^4)) with (A*x) by (unfold A;ring).
 split.
 - replace (574+2*Z.of_nat k) with (373+(201+2*Z.of_nat k)) by ring.
   rewrite Z.pow_add_r by lia. rewrite Z.mul_shuffle1.
   apply Z.mul_le_mono_nonneg;[|exact (proj1 Range)| |exact L];apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia.
 - replace (581+2*Z.of_nat k) with (375+(206+2*Z.of_nat k)) by ring.
   rewrite (Z.pow_add_r 2 375) by lia. rewrite Z.mul_shuffle1.
   apply Z.mul_le_mono_nonneg;[|exact (proj2 Range)|apply Z.mul_nonneg_nonneg;lia|exact R].
   refine (Z.le_trans _ _ _ _ (proj1 Range)). apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|exact N].
Qed.

Lemma base_scale k e : (4<=k)%nat -> 0<=e -> e+2*Z.of_nat k+582<=pK k ->
 2^e*basePrice k<=row_scale k 1.
Proof.
 intros K E T. apply (Z.mul_le_mono_pos_r _ _ _ (proj1 (proj2 (initial_ratio k K)))).
 rewrite <-Z.mul_assoc. refine (Z.le_trans _ _ _
   (Z.mul_le_mono_nonneg_l _ _ _ (Z.pow_nonneg 2 e ltac:(lia)) (proj2 (entry_band k K))) _).
 rewrite Z.mul_assoc,<-Z.pow_add_r,Z.mul_comm by lia.
 apply Z.mul_le_mono_nonneg_l;[pose proof (scale_pos k 1);lia|unfold base_power;apply Z.pow_le_mono_r;lia].
Qed.
End lin3e550_early.

Module lin3e641_seed.
Import lin3e39_inst lin3e305_room lin3e549_second lin3e549_curve lin3e550_early lin3e83_law lin3e92_crossz.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lamT row_scale basePrice lam3.
Lemma scale_level k : 1<=k -> (3*pK k=23*4^Z.of_nat k-11)%Z.
Proof.
 intro K. pose proof (uK_l k K) as Y. unfold uK in Y. rewrite pK_l. lia.
Qed.
Local Open Scope Z_scope.
(* One allowance covers either multiplier at every visit. *)
Definition covers k i V h :=
 0<V /\ 16*(4*lamT i)^Z.of_nat h*V<=row_scale k i.
Fixpoint bound_age a := match a with O=>9%nat | S b=>(4*bound_age b+12)%nat end.
Lemma age_floor a : (a+9<=bound_age a)%nat.
Proof. induction a;cbn [bound_age];lia. Qed.
Lemma bound_exact a : Z.of_nat (bound_age a)+4=13*4^Z.of_nat a.
Proof.
 induction a as [|a IH];[reflexivity|]. cbn [bound_age].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma age_five k : (5<=k)%nat -> (48<=bound_age (k-4))%nat.
Proof. intro K. pose proof (bound_exact (k-4)). pose proof (lin3e137_cnt.pow4_lin (k-4)). lia. Qed.
(* The first two budgets are tight. The remaining slack is
   38/3 times (4^d - 1 - 3d) for d=k-4. *)
Lemma budget_size k : (4<=k)%nat ->
 150*Z.of_nat (bound_age (k-4))+2*Z.of_nat k+601+36*Z.of_nat (k-4)<=pK k.
Proof.
 intro K. pose proof (scale_level k ltac:(lia)) as E. pose proof (bound_exact (k-4)) as B.
 replace (Z.of_nat k) with (Z.of_nat (k-4)+4) in E by lia.
 rewrite Z.pow_add_r in E by lia.
 pose proof (lin3e137_cnt.pow4_lin (k-4)). lia.
Qed.
Theorem covers_all k : (4<=k)%nat ->
 covers k 1 (basePrice k) (bound_age (k-4)).
Proof.
 intro K. pose proof (budget_size k K) as U. pose proof (base_positive k K) as B.
 split;[exact B|]. set (t:=Z.of_nat (bound_age (k-4))) in *.
 refine (Z.le_trans _ _ _ _ (base_scale k (150*t+4) K ltac:(lia) ltac:(lia))).
 apply Z.mul_le_mono_nonneg_r;[lia|].
 replace (150*t+4) with (4+150*t) by ring.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. change (2^4) with 16.
 apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;split;vm_compute;discriminate].
Qed.
End lin3e641_seed.

Module lin3e550_scale.
Import lin3e27_geo lin3e38_k2 lin3e39_inst lin3e20_zone lin3e546_gate lin3e38_fin lin3e223_place lin3e504_band lin3e304_many lin3e547_product
 lin3e547_bounds lin3e547_unit lin3e305_room lin3e641_seed lin3e309_factors lin3e311_kappa lin3e305_transfer.
Local Open Scope nat_scope. Local Open Scope Z_scope.
(* The budget for row two also covers the root calls which
   supply it.  A call needs four root dates plus the prefix. *)
Lemma safe_calls k Q : (4<=k)%nat -> (Q<=4*bound_age (k-4)+11)%nat ->
 rootLimit k Q.
Proof.
 intros K U. apply safe_date;[exact K|]. pose proof (budget_size k K). lia.
Qed.
Lemma safe_early ka Q : (4<=ka)%nat -> (Q<=47)%nat -> rootLimit ka Q.
Proof. intros K U. apply safe_calls;[exact K|]. pose proof (age_floor (ka-4)). lia. Qed.
Local Opaque limitMass.
Lemma root_constant ka : (4<=ka)%nat -> 16*kapT ka 0<=row_scale ka 0.
Proof.
 intro K. pose proof (proj1 (ceiling_bounds ka K)).
 change (16*kap2K ka<=68317413376*root_power ka). lia.
Qed.
End lin3e550_scale.

Module lin3h14_line.
Import lin3e27_geo lin3e38_k2 lin3e83_law lin3e92_inv lin3e224_class lin3e227_relay.
Local Open Scope Z_scope.
Notation massZ ka x := (vL lam2 (kap2K ka) x) (only parsing).
Theorem mass_form ka i t :
 (3<=ka)%nat -> expOK i (2+t) ->
 massZ ka (balanceAt ka i t)=magnify ka*(17*Yq ka i (2+t)*(5*Bq ka-1)).
Proof.
 intros K E. unfold balanceAt. rewrite factor_balance.
 rewrite (vv_tok ka K i (2+t)%nat ltac:(lia) E). reflexivity.
Qed.
Lemma yq_shift ka i j :
 (2<=j)%nat -> expOK i j -> Yq ka (i+3) (S j)=16336*Yq ka i j.
Proof.
 intros J E. unfold expOK in E. unfold Yq. rewrite !p2_pow.
 replace (S j-2)%nat with (S (j-2)) by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 replace (4*Z.of_nat (i+3)-6-8*Z.succ (Z.of_nat (j-2)))
   with (4+(4*Z.of_nat i-6-8*Z.of_nat (j-2))) by lia.
 rewrite Z.pow_add_r by lia. change (2^4) with 16. ring.
Qed.
Theorem shift_mass ka i t :
 (3<=ka)%nat -> expOK i (2+t) ->
 massZ ka (balanceAt ka (i+3) (S t))=16336*massZ ka (balanceAt ka i t).
Proof.
 intros K E.
 rewrite (mass_form ka (i+3) (S t) K) by (unfold expOK in *;lia).
 rewrite (mass_form ka i t K E).
 change (2+S t)%nat with (S (2+t)).
 rewrite (yq_shift ka i (2+t) ltac:(lia) E). ring.
Qed.
End lin3h14_line.

Module lin3h08_path.
Import lin3e526_join lin3e526_path.
Local Open Scope nat_scope.
Definition open_upT := open_upO true.
Definition path_stopT := path_stopO true.
End lin3h08_path.

Module lin3e599_cross.
Import Individual62 lin3e203_ret lin3e532_budget lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Lemma cross_budget I p f :
 p+3<=I -> creditAt I p f -> (power p<=Z.of_nat f)%Z.
Proof.
 intros A H. pose proof (compare_p4 _ _ A). unfold creditAt,power in *.
 rewrite <-!p4_eq in *. lia.
Qed.
End lin3e599_cross.

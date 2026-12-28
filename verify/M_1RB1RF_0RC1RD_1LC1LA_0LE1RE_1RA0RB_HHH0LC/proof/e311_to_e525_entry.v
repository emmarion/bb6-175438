(* 52 former files, each a module of its old name. *)
From L3 Require lin3e309_normalize.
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
Notation calls := (@lin3h15_e525_plan.calls false).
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
 lin3e526_path lin3e36_res lin3e368_origin lin3e373_lift lin3e610_place lin3h05_origin lin3h07_shift lin3e93_sweep lin3e213_train.
Local Open Scope nat_scope.
Theorem shift_roomO o n Fb Q s m Bs ts r Rt z :
 let ka:=level n in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 roomAtO o n Q -> carryData ka b u s m -> ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
 gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\
 freeAtO o n Fb Rt (S Q) z dst.
Proof.
 intros ka b u D C G V Gap.
 destruct (lt_dec Q (first_dateO o ka)) as [Early|Late].
 - assert (K:4+origin o<=ka).
   { unfold first_dateO in Early. pose proof (Nat.Div0.mul_div_le (2*origin o+(ka-12)) 8).
     destruct o;cbn [origin] in *;lia. }
   unfold freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_lt _ _) Early).
   replace (indexO o Q+16) with (b+8) by (unfold b;lia).
   pose proof (shift_return_word o n Fb (S Q) s m Bs ts r Rt z K Early) as M.
   destruct (next_date o Q) as (_ & E2 & E3).
   cbv zeta in M. rewrite E2,E3 in M. exact (M C V G Gap).
 - exact (shift_matureO o n Fb Q s m Bs ts r Rt z ltac:(fold ka;lia) D C G V Gap).
Qed.
Lemma token_height p y : (p4 (S p)<=Z.of_nat y)%Z -> 2<=y.
Proof. rewrite fourS. pose proof (four_pos p). lia. Qed.

Theorem shift_tokenO o n Fb Q s m Bs y r Rt z :
 let ka:=level n in
 roomAtO o n Q -> carryData ka (indexO o Q+8) (S (S (countO o Q))) s m ->
 ge2 Bs -> 2<=y ->
 gapsR Bs ([S0]^^(y-2) *> mk6 *> r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeftO o n Fb Q) (btoks Bs)) [2;y] [Tp] r -[tm]->+ dst /\
 freeAtO o n Fb Rt (S Q) z dst.
Proof.
 intros ka Room Data Ge Y Gap.
 rewrite <-(proj1 (token_front y Bs _ r)).
 apply (shift_roomO o n Fb Q s m (N.of_nat y::Bs) [Tp] r Rt z Room Data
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
Lemma walk_shift o n Fb R Q z c T post :
 let k:=level n in freeAtO o n Fb R Q z c -> (forall X G, AscW (upperP k) X (atDateO o k Q) G z R (Z.to_N X) post T) ->
 (forall s x Bs ts r, carryData k (indexO o Q+8) (S (S (countO o Q))) s x -> lin3e20_asc.ge2 Bs -> lin3w_wipe.startsPO' ts=true ->
  gapsR Bs (rs (tl0 ts) r)=[S0]^^(N.to_nat (bigToken s x-2)) *> denZ (upperP k) post T ->
  exists dst, lin3w_wipe.CHr (ls (freeLeftO o n Fb Q) (btoks Bs)) [] ts r -[tm]->+ dst /\ freeAtO o n Fb T (S Q) post dst) ->
 exists dst,c -[tm]->+ dst /\ freeAtO o n Fb T (S Q) post dst.
Proof.
 intros k H W Shift.
 destruct (open_upO _ _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDateO in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W (lin3e526_path.freeLeftO o n Fb Q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 destruct (Shift s x Bs (repeat Tp (S (N.to_nat (b-2)))) _ C Ge eq_refl Gap) as (last & Move & F).
 exists last. split;[|exact F]. refine (progress_trans _ _ _ _ Run _).
 unfold Walk. unfold lin3w_wipe.CHr in Move.
 pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as U.
 rewrite app_nil_r in U. rewrite U in Move.
 replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Move.
Qed.
Theorem free_stepO o n Fb R Q z z' c :
 let ka:=level n in roomAtO o n Q ->
 freeAtO o n Fb R Q z c ->
 (forall X, AscV (upperP ka) X (atDateO o ka Q) z (Z.to_N X) z') ->
 exists dst, c -[tm]->+ dst /\ freeAtO o n Fb R (S Q) z' dst.
Proof.
 intros ka M H T.
 apply (walk_shift o n Fb R Q z c R z' H (fun X G=>ascV_W _ _ _ _ _ _ (T X) G R)).
 intros s x Bs ts r C G V Gap.
 exact (shift_roomO o n Fb Q s x Bs ts r R z' M C G V Gap).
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
 | S p=>exists t, Rise (upperP ka) (balanceAt ka (20-3*lineOg+8*Q) (3-lineOg+2*Q)) z t /\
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
Definition atShortO o n Fb R Q ds ss dst :=
 let ka:=level n in let i:=indexO o Q in let t:=countO o Q in
 exists u x, carryData ka (i+8) (S (S t)) u x /\
 stopped_rows ds ss (balanceAt ka i t) u x (freeLeftO o n Fb Q) R dst.
Definition atShort := atShortO false.
Theorem path_stopO o n Fb R Q d ds row t c :
 let ka:=level n in
 dP d=upperP ka ->
 shortPath d ds row t (atDateO o ka Q) ->
 freeAtO o n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst, c -[tm]->+ dst /\ atShortO o n Fb R Q (d::ds) (row::t) dst.
Proof.
 intros ka E H F.
 destruct (open_upO _ _ _ _ _ _ _ F) as (u & x & Y & A & B & C & ->).
 pose proof (shortPath_sound _ _ _ _ _ H) as Run. unfold run_rows in Run.
 rewrite E in Run.
 destruct (Run u x Y B C (freeLeftO o n Fb Q) R) as (dst & P & D).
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
Theorem restore_all n Fb R Q ds ss e h rear c :
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 let r:=balanceAt ka i t in let z:=sizeD (child_size ds) (e-2) in
 roomAt n Q -> scales3 (child_size ds) (e-2) ->
 stored e h rear R -> Fin rear -> (2*power z<=Z.of_nat h)%Z ->
 atShort n Fb R Q ds ss c ->
 fundedResult ds ss r e /\
 exists dst T, c -[tm]->+ dst /\ replaced ds ss r e h rear T /\
 freeAt n Fb T (S Q) (newRows ds ss r e) dst.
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
 destruct (shift_tokenO false n Fb Q s m Bs v _ T _ D C Ge Min Gap) as (dst & Path & Out).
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
 contact_info C x v /\
 exists Bs, ge2 Bs /\ dst=contact_at C x v (ls l (btoks Bs)) (den Rt 0inf) /\
 forall y R P, gapsR Bs ([S0]^^(y-2) *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *> denZ P (refill ds ss r y) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l T.
 - destruct ss;[|contradiction]. destruct T as (_ & I & E). split;[exact I|].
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
   destruct (IH z r' u m (ls l (btoks Bs)) T) as (I & Us & Ge & E & A).
   split;[exact I|]. exists (Us++Bs). split;[apply Forall_app;exact (conj Ge Y)|].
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
 (debtR (endHeight q p) (endValue q p d) mod 4=0)%Z.
Proof. unfold debtR,endValue,dvValue. rewrite fourS. lia. Qed.
Lemma gap_mod g f cost :
 (Z.of_nat g=Z.of_nat f-cost)%Z -> (cost mod 4=0)%Z -> g mod 4=f mod 4.
Proof. intros H C. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod. lia. Qed.
Section Far. Context {ic:lin3e476_step.Far}.
Definition measured n Fb bare j f Q (db:bool) p z c :=
 creditAt (reserve_at bare j) p f /\
 exists R,mk6 *> (if db then trainE p f (right_at bare j)
                 else end_train p f (right_at bare j))=den R 0inf /\ freeAt n Fb R Q z c.
End Far.
End lin3e602_drive.

Module lin3e540_touch.
Import lin3e9_inv lin3e20_zone lin3e41_tow lin3e223_place lin3e227_relay lin3e203_ret lin3e359_return lin3e371_row lin3e221_loop lin3e525_relay lin3e526_path
 lin3r_rules lin3r_round lin3b2_rle lin3c3_marker lin3e476_step lin3e491_instances lin3e371_end lin3e532_budget lin3e306_descend lin3e306_contact
 lin3e299_loose lin3e539_limit lin3e539_unwind lin3e521_scale lin3e306_gap lin3e610_shift lin3e93_sweep lin3e398_chain lin3e240_guard lin3e537_drive
 lin3e602_drive.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque balanceAt btoks p4.
Section Far. Context {ic:lin3e476_step.Far}.
Definition atDate ka Q := balanceAt ka (20+8*Q) (3+2*Q).
(* The date from a drive to a contact up to the next room; the train carries its own witnesses. *)
Theorem marked_drive n Fb Q ds ss C x v c p bare j f :
 let i:=reserve_at bare j in
 let ka:=level n in let r:=atDate ka Q in let e:=dbHeight C p in
 roomAt n Q -> spacing C p -> e+3<=i ->
 drives (upperP ka) ds ss r C x v ->
 measured n Fb bare j f Q false p (zoneT ds ss [loose C v]) c ->
 exists b dst,b<=f /\ b mod 4=f mod 4 /\ c -[tm]->+ dst /\
 measured n Fb bare j b (S Q) true e (refill ds ss r (Z.to_nat (reward C p x v))) dst.
Proof.
 intros i ka r e Reset Space Budget D0 (Money & R & Eq & F).
 change (mk6 *> end_train p f (right_at bare j)=den R 0inf) in Eq.
 destruct (free_up _ _ _ _ _ _ F) as (s & m & Y0 & Data & A & B & ->).
 destruct (D0 s m Y0 A B (freeLeft n Fb Q) R)
   as (mid & Move & H).
 destruct (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H) as ((Band & Ready) & Bs & Ge & E & Gap).
 pose proof (db_scale _ _ Space) as Size.
 destruct Space as (L & U).
 assert (D:p<e) by (unfold e;unfold PEof in *;clear - Size U;lia).
 destruct (spend i p e f D Budget Money) as (Room & Pay).
 set (h:=lin3e306_descend.left_gap C v).
 destruct (train_stop (PEof C) p (lin3e306_gap.deficit C x h) (contact_mass C x h)
   (ls (freeLeft n Fb Q) (btoks Bs)) f (right_at bare j) L ltac:(clear - U;lia)
   Band Ready ltac:(change (power e<=Z.of_nat f)%Z;clear - Room;lia))
   as (y & b & (Big & Token & Balance & Cost) & Run).
 rewrite Eq in Run. unfold contact_at in E. unfold h in Run. rewrite <-E in Run.
 destruct (store_train e b (right_at bare j) y (right_finite bare j)) as (T & Store & _).
 specialize (Gap y T (upperP ka)). unfold stored in Store. rewrite <-Store in Gap.
 change (p4 (S e)<=Z.of_nat y)%Z in Big.
 destruct (shift_tokenO false n Fb Q s m Bs y (trainE e b (right_at bare j)) T _ Reset Data Ge (token_height e y Big) Gap)
   as (dst & Path & Out).
 pose proof (debt_nonnegative (PEof C) p (lin3e306_gap.deficit C x h)
    ltac:(unfold scales4;clear - U L;lia) (proj2 Band)) as Nonneg.
 exists b,dst. split;[clear - Cost Nonneg;lia|].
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
Lemma uniquely_read P rs us :
 solid P rs -> gapsOf P rs=gapsOf P us -> rs=us.
Proof.
 intro F. revert us. induction F as [|x l H T IH];intros [|y t] E;try discriminate;[reflexivity|].
 injection E as A B. change (Z.to_N (KR P+4-3*x)=Z.to_N (KR P+4-3*y)) in A. f_equal;[lia|exact (IH _ B)].
Qed.
Definition rootShape ka Q z :=
 let P:=upperP ka in
 exists rs G a b t,
 z=lvOf P (rs,G,a,b)::t /\ solid P rs /\
 rs=writes ka Q (markerAt 2 Q) /\
 ordinary Q (length rs,G,a,b).
Lemma read_root ka Q rs G a b t :
 rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t) ->
 rs=writes ka Q (length rs) /\ ordinary Q (length rs,G,a,b).
Proof.
 intros (us & U & i & j & s & Eq & F & E & O).
 change ((gapsOf (upperP ka) rs++[G],a,b)::t=(gapsOf (upperP ka) us++[U],i,j)::s) in Eq.
 injection Eq as X -> -> _.
 apply (f_equal (@removelast N)) in X. rewrite !removelast_last in X.
 symmetry in X. pose proof (uniquely_read _ _ _ F X). subst rs.
 split;[|exact O]. destruct O as [_ B]. change (length us=markerAt 2 Q) in B.
 rewrite B. exact E.
Qed.
End lin3e544_head.

Module lin3e546_gate.
Import lin3e20_zone lin3e34_tr lin3e223_place lin3e503_direct lin3e38_fin lin3e255_tick lin3e505_clock lin3e525_tick lin3e525_plan lin3e259_index
 lin3e540_touch lin3e38_k2 lin3e505_pay lin3e544_head lin3e546_all.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Notation rootLimit := (@lin3h17_e546_gate.rootLimit false).
Notation limit_iff := (@lin3h17_e546_gate.limit_iff false).
Definition rootTests ka Q rs (a:option N) :=
 let P:=upperP ka in let r:=atDate ka Q in
 (forall i j k, budgeted (root ka i j k) r rs) /\
 match a with
 | Some _ => merge_test P (D02K ka) (lastPaid P r rs)
 | None => True
 end.
Theorem exact_payments ka Q rs G a b t :
 4<=ka -> rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t) ->
 (rootTests ka Q rs a <-> rootLimit ka Q).
Proof.
 intros K I. destruct (read_root _ _ _ _ _ _ _ I) as [E O].
 pose proof (proj2 O) as X. change (length rs=markerAt 2 Q) in X.
 pose proof (old_enough _ _ O) as M. change (length rs<=Q) in M.
 unfold rootTests,atDate. rewrite <-amount_at,E,limit_iff,<-X by assumption.
 split.
 - intros [B _]. exact (must_fit _ _ _ _ _ _ K M (B 0 0 0)).
 - intro H. destruct (all_dates _ _ _ _ _ _ K H O) as [L F]. split.
   + assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
     intros i j k. exact (conj (root_ok ka i j k ltac:(lia)) (conj U L)).
   + destruct a;[|constructor]. unfold lastPaid. rewrite last_out by assumption. exact F.
Qed.
End lin3e546_gate.

Module lin3e547_product.
Import lin3e38_fin lin3e259_index lin3e27_geo lin3e38_k2 lin3e504_hist lin3e546_gate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3h15_e504_hist.due kap2K.
Definition startMass ka := vL lam2 (kap2K ka) (due ka 0).
Definition limitMass ka := vL lam2 (kap2K ka) (M2K ka).
Definition increase Q :=
 let m:=markerAt 2 Q in muL lam2^Z.of_nat m*lam2^Z.of_nat (Q-m).
Theorem full_limit ka Q :
 rootLimit ka Q <-> increase Q * startMass ka<=limitMass ka.
Proof.
 unfold lin3h17_e546_gate.rootLimit,increase,startMass,limitMass. cbv zeta.
 set (m:=markerAt 2 Q).
 assert (H:(m<=Q)%nat) by (unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 replace (lam2^Z.of_nat Q) with (lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)).
 2:{ rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 set (t:=vL lam2 (kap2K ka) (due ka 0)).
 replace (muL lam2^Z.of_nat m*(lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)*t))
    with (lam2^Z.of_nat m*(muL lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)*t)) by ring.
 rewrite <-Z.mul_le_mono_pos_l by (apply Z.pow_pos_nonneg;unfold lam2;lia). reflexivity.
Qed.
End lin3e547_product.

Module lin3e547_amount.
Import lin3e227_relay lin3e525_plan lin3e38_sz lin3e309_rate lin3e309_normalize lin3e309_factors lin3e83_law lin3e134_tok lin3e38_l1c lin3e224_balance
 lin3e224_class lin3e224_guard lin3e92_inv lin3e547_product.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma sizeStart ka : (4<=ka)%nat ->
 2^105*Yq ka 20 5*root_power ka<=startMass ka*base_power ka<=
 2^109*Yq ka 20 5*root_power ka.
Proof.
 intro H. assert (K:(3<=ka)%nat) by lia.
 assert (F:expOK 20 5) by (unfold expOK;lia).
 unfold startMass,root_power. rewrite amount_at. unfold balanceAt. change (20+8*0)%nat with 20%nat. change (2+(3+2*0))%nat with 5%nat.
 rewrite factor_balance,(vv_tok ka K 20 5 ltac:(lia) F),raised_power.
 replace (magnify ka*(17*Yq ka 20 5*(5*Bq ka-1)))
  with (magnify ka*(17*(5*Bq ka-1))*Yq ka 20 5) by ring.
 apply normalized.
 - exact (proj1 (lin3e134_tok.A_big ka K)).
 - apply base_four.
 - apply lin3e92_inv.Yq_pos;auto;lia.
 - unfold magnify. apply magnification.
   + exact (lin3e38_sz.A_big _ (lin3e38_sz.regP ka K)).
   + unfold upperSlope. rewrite (FF_A ka K). reflexivity.
 - exact (cubic_factor _ K).
Qed.
Lemma firstY ka :
 2^(2*Z.of_nat ka+94)<=Yq ka 20 5<=2^(2*Z.of_nat ka+98).
Proof.
 unfold Yq,cqK,uK. rewrite !p2_pow,lin3e134_tok.pow4_2 by lia.
 change (Z.of_nat (5-2)) with 3. change (Z.of_nat 20) with 20.
 rewrite !Z.pow_add_r by lia.
 pose proof (Z.pow_pos_nonneg 2 (2*Z.of_nat ka) ltac:(lia) ltac:(lia)).
 lia.
Qed.
End lin3e547_amount.

Module lin3e547_rate.
Import lin3e259_index lin3e27_geo lin3e547_product.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition L0 := lam2.
Definition L1 := muL lam2.
Lemma rates :
 2^2303<=L0^64 /\ L0<=2^36 /\ 2^2431<=L1^64 /\ L1<=2^38.
Proof. vm_compute. repeat split;discriminate. Qed.
Lemma speed Q :
 2^(2367*Z.of_nat Q)<=increase Q^64 /\ increase Q<=2^(37*Z.of_nat Q+1).
Proof.
 set (m:=markerAt 2 Q).
 assert (M:(m<=Q /\ Q<=2*m<=Q+1)%nat).
 { unfold m,markerAt. pose proof (Nat.div_mod (Q+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia)). lia. }
 assert (p2:forall n,0<=2^n) by (intro;apply Z.pow_nonneg;discriminate).
 destruct rates as (A & B & C & D).
 change (2^(2367*Z.of_nat Q)<=(L1^Z.of_nat m*L0^Z.of_nat (Q-m))^64 /\
   L1^Z.of_nat m*L0^Z.of_nat (Q-m)<=2^(37*Z.of_nat Q+1)).
 assert (U:0<=L0 /\ 0<=L1) by (unfold L0,L1,muL,lam2;(clear;lia)).
 split.
 - rewrite Z.pow_mul_l,<-!Z.pow_mul_r by (clear;lia).
   rewrite (Z.mul_comm (Z.of_nat m) 64),(Z.mul_comm (Z.of_nat (Q-m)) 64).
   rewrite !Z.pow_mul_r by (clear;lia).
   transitivity ((2^2431)^Z.of_nat m*(2^2303)^Z.of_nat (Q-m)).
   + rewrite <-!Z.pow_mul_r,<-Z.pow_add_r by (clear;lia). apply Z.pow_le_mono_r;[reflexivity|clear - M;lia].
   + apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg,p2|apply Z.pow_le_mono_l;exact (conj (p2 _) C)|apply Z.pow_nonneg,p2|apply Z.pow_le_mono_l;exact (conj (p2 _) A)].
 - transitivity ((2^38)^Z.of_nat m*(2^36)^Z.of_nat (Q-m)).
   + apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg,U|apply Z.pow_le_mono_l;exact (conj (proj2 U) D)|apply Z.pow_nonneg,U|apply Z.pow_le_mono_l;exact (conj (proj1 U) B)].
   + rewrite <-!Z.pow_mul_r,<-Z.pow_add_r by (clear;lia). apply Z.pow_le_mono_r;[reflexivity|clear - M;lia].
Qed.
End lin3e547_rate.

Module lin3e547_unit.
Import lin3e27_geo lin3e309_factors lin3e83_law lin3e547_product lin3e547_amount lin3e547_rate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque startMass.
Definition slow Q := 2367*Z.of_nat Q/64.
Lemma lower_speed Q : 2^slow Q<=increase Q.
Proof.
 assert (P:0<increase Q).
 { unfold increase. apply Z.mul_pos_pos;apply Z.pow_pos_nonneg;unfold muL,lam2;lia. }
 apply Z.le_ngt. intro E.
 pose proof (Z.pow_lt_mono_l (increase Q) (2^slow Q) 64 ltac:(lia) ltac:(lia)) as T.
 refine (Z.lt_irrefl _ (Z.le_lt_trans _ _ _ _ T)).
 rewrite <-Z.pow_mul_r by (unfold slow;lia).
 eapply Z.le_trans;[|exact (proj1 (speed Q))]. apply Z.pow_le_mono_r;unfold slow;lia.
Qed.
Lemma initial_ratio ka : (4<=ka)%nat ->
 let X:=root_power ka in let B:=base_power ka in
 0<X /\ 0<B /\ 0<startMass ka /\
 2^(199+2*Z.of_nat ka)*X<=startMass ka*B<=2^(207+2*Z.of_nat ka)*X.
Proof.
 intros K X B. assert (U:0<X) by (unfold X,root_power;apply Z.pow_pos_nonneg;lia).
 assert (V:0<B) by (unfold B,base_power,pK;apply Z.pow_pos_nonneg;lia).
 pose proof (firstY ka) as [A C].
 destruct (sizeStart ka K) as [L H]. fold X B in L,H.
 assert (D:2^(199+2*Z.of_nat ka)*X<=startMass ka*B).
 { eapply Z.le_trans;[|exact L]. apply Z.mul_le_mono_nonneg_r;[lia|].
   replace (199+2*Z.of_nat ka) with (105+(2*Z.of_nat ka+94)) by lia.
   rewrite Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg_l;lia. }
 split;[exact U|]. split;[exact V|]. split.
 - pose proof (Z.pow_pos_nonneg 2 (199+2*Z.of_nat ka) ltac:(lia) ltac:(lia)). nia.
 - split;[exact D|]. eapply Z.le_trans;[exact H|]. apply Z.mul_le_mono_nonneg_r;[lia|].
   replace (207+2*Z.of_nat ka) with (109+(2*Z.of_nat ka+98)) by lia.
   rewrite Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg_l;lia.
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
Definition cycleInput d r q j G : input :=
 (inputAt (dlam d) (dkap d) r (S q),(S j,G,None,None)).
Definition cycleCore d := passAt (dlam d) (dkap d).
Definition paidGap d x := (Z.to_N (fromRow d x)-2)%N.
Lemma restored_token d x :
 rich (dP d) (paidGap d x) -> Z.of_N (paidGap d x)=fromRow d x-2.
Proof.
 unfold rich,paidGap. pose proof (lin3e213_train.four_pos (dP d)) as B.
 lia.
Qed.
(* The last three payments determine the gap left after a cycle. *)
Theorem fields_cycle d r q j G :
 2<=dlam d -> (j<=q)%nat ->
 atR d 4 (cycleInput d r q j G)=
 cycleInput d r (S (S (S (S q)))) (S (S j)) (paidGap d (cycleCore d r q j)).
Proof.
 intros L J. destruct (cycle_payments (dlam d) (dkap d) r L q j J) as (_ & B & C & X & _).
 unfold paidGap,fromRow,trainAt,cycleCore. rewrite <-B,<-C,<-X. reflexivity.
Qed.
End lin3e549_field.

Module lin3e549_gate.
Import lin3e27_geo.
Local Open Scope Z_scope.
Definition priceTest l C a m := muL l^Z.of_nat m*a<l^Z.of_nat m*C.
End lin3e549_gate.

Module lin3e546_cut.
Local Open Scope nat_scope.
Notation prior_limit := (@lin3h17_e546_cut.prior_limit false).
End lin3e546_cut.

Module lin3e549_bounds.
Import lin3e530_ledger lin3e27_geo lin3e38_k2 lin3e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque kap2K lin3h15_e504_hist.due.
Notation starting_at := (@lin3h17_e549_bounds.starting_at false).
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

Module lin3e549_normal.
Import lin3e257_exit lin3e27_geo lin3e39_inst lin3e302_pure lin3e549_gate lin3e223_place lin3e304_many lin3e547_product lin3e549_second lin3e302_rise.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition regularPrice ka u := lam3^Z.of_nat u*basePrice ka.
Definition accepts ka u := priceTest lam3 (threshold ka 1) (regularPrice ka u) (u/2).
Local Opaque lam3 startMass factor.
Lemma shifted_power l u :
 lamNext l*l^Z.of_nat (2*S (S u))*(lamNext l^Z.of_nat u*(muL l*l^2))=
 muL l^Z.of_nat (2*S (S u)-1)*l^Z.of_nat (4*S (S u)).
Proof.
 rewrite <-mass_powers.
 replace (2*S (S u)-1)%nat with ((2*u+1)+2)%nat by lia.
 replace (4*S (S u))%nat with ((2+(2*S (S u)))+(4*u+3-(2*u+1)))%nat by lia.
 rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia.
 change (Z.of_nat 2) with 2. unfold lamNext. ring.
Qed.
Lemma regular_transfer ka u :
 upward (upperP ka) lam2 (2*S (S u)) (lam2^Z.of_nat (4*S (S u))*startMass ka)=regularPrice ka u.
Proof.
 unfold upward,regularPrice,basePrice.
 change lam3 with (lamNext lam2).
 apply exact_quotient.
 - pose proof (lamNext_ge lam2 ltac:(unfold lam2;lia)).
   pose proof (Z.pow_pos_nonneg lam2 (Z.of_nat (2*S (S u))) ltac:(unfold lam2;lia) ltac:(lia)). nia.
 - pose proof (shifted_power lam2 u) as H.
   replace (factor (upperP ka) lam2*muL lam2^Z.of_nat (2*S (S u)-1)*
        (lam2^Z.of_nat (4*S (S u))*startMass ka)) with
     (factor (upperP ka) lam2*(muL lam2^Z.of_nat (2*S (S u)-1)*lam2^Z.of_nat (4*S (S u)))*startMass ka)
     by ring.
   rewrite <-H. ring.
Qed.
End lin3e549_normal.

Module lin3e549_curve.
Import lin3e27_geo lin3e39_inst lin3e549_gate lin3e549_second lin3e549_normal lin3e547_unit lin3e302_positive.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma price_before l B X u :
 2<=l -> 0<X ->
 priceTest l B (l^Z.of_nat (S u)*X) (S u/2) ->
 priceTest l B (l^Z.of_nat u*X) (u/2).
Proof.
 intros L P. unfold priceTest.
 assert (E:(S u/2=u/2 \/ S u/2=S (u/2))%nat).
 { pose proof (Nat.div_mod u 2 ltac:(lia)). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
   pose proof (Nat.div_mod (S u) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)). lia. }
 assert (M:2<=muL l) by (unfold muL;lia).
 set (v:=muL l^Z.of_nat (u/2)*(l^Z.of_nat u*X)) in *.
 destruct E as [E|E];rewrite E,!Nat2Z.inj_succ,!Z.pow_succ_r by lia.
 - replace (muL l^Z.of_nat (u/2)*(l*l^Z.of_nat u*X)) with (l*v) by (unfold v;ring). nia.
 - replace (muL l*muL l^Z.of_nat (u/2)*(l*l^Z.of_nat u*X)) with (l*(muL l*v)) by (unfold v;ring).
   rewrite <-Z.mul_assoc,<-Z.mul_lt_mono_pos_l by lia. nia.
Qed.
Lemma base_positive ka : (4<=ka)%nat -> 0<basePrice ka.
Proof.
 intro K. unfold basePrice.
 pose proof (proj1 (proj2 (proj2 (initial_ratio ka K)))) as B.
 apply Z.mul_pos_pos;[apply factor_pos;unfold lam2;lia|].
 apply Z.mul_pos_pos;[unfold muL,lam2;lia|]. apply Z.mul_pos_pos;[unfold lam2;lia|exact B].
Qed.
Local Opaque basePrice lam3.
Theorem earlier_accepts ka u v :
 (4<=ka)%nat -> (u<=v)%nat -> accepts ka v -> accepts ka u.
Proof.
 intros K B. induction B as [|v B IH];[auto|].
 intro H. apply IH. exact (price_before lam3 _ _ v
    (lamNext_ge lam2 ltac:(unfold lam2;lia)) (base_positive ka K) H).
Qed.
End lin3e549_curve.

Module lin3e550_gain.
Import lin3e27_geo lin3e39_inst lin3e549_gate lin3e304_many lin3e549_second lin3e549_normal lin3e549_curve.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition extraBits u := 5*Z.of_nat (u/2/3).
Lemma triple_lift : 2^5*lam3^3<=muL lam3^3.
Proof. vm_compute. discriminate. Qed.
Lemma high_scale : 2<=lam3<=2^148.
Proof. split;vm_compute;discriminate. Qed.
Local Opaque lam3.
Lemma extra_power a b :
 (2^5)^Z.of_nat a*lam3^Z.of_nat (3*a+b)<=muL lam3^Z.of_nat (3*a+b).
Proof.
 pose proof high_scale as [L _].
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,!Z.pow_add_r by lia.
 rewrite !Z.pow_mul_r by lia. change (Z.of_nat 3) with 3.
 rewrite Z.mul_assoc,<-Z.pow_mul_l by lia.
 apply Z.mul_le_mono_nonneg.
 - apply Z.pow_nonneg. apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia].
 - apply Z.pow_le_mono_l. split;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact triple_lift].
 - apply Z.pow_nonneg;lia.
 - apply Z.pow_le_mono_l;unfold muL;lia.
Qed.
Lemma pay_growth u :
 2^extraBits u*lam3^Z.of_nat (u/2)<=muL lam3^Z.of_nat (u/2).
Proof.
 unfold extraBits. rewrite Z.pow_mul_r by lia.
 pose proof (extra_power (u/2/3) (u/2 mod 3)) as H.
 rewrite <-(Nat.div_mod (u/2) 3 ltac:(lia)) in H. exact H.
Qed.
Local Opaque regularPrice.
Theorem extra_cost ka u :
 (4<=ka)%nat -> accepts ka u ->
 2^extraBits u*regularPrice ka u<threshold ka 1.
Proof.
 intros K H. unfold accepts,priceTest in H.
 pose proof (proj1 high_scale) as L.
 apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ (Z.pow_pos_nonneg lam3 (Z.of_nat (u/2)) ltac:(lia) ltac:(lia)))).
 rewrite Z.mul_assoc,(Z.mul_comm (_^_) (2^_)).
 eapply Z.le_lt_trans;[apply Z.mul_le_mono_nonneg_r;[|exact (pay_growth u)]|exact H].
 change (0<=lam3^Z.of_nat u*basePrice ka).
 apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|pose proof (base_positive _ K);lia].
Qed.
End lin3e550_gain.

Module lin3e553_scan.
Import lin3e27_geo lin3e39_inst lin3e549_normal lin3e550_gain.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Definition upperAmount ka u := (regularPrice ka u-kap3K ka)/(lam3-1).
Lemma recover_price ka u r :
 vL lam3 (kap3K ka) r=regularPrice ka u -> upperAmount ka u=r.
Proof.
 intro E. unfold upperAmount. rewrite <-E. unfold vL.
 replace ((lam3-1)*r+kap3K ka-kap3K ka) with (r*(lam3-1)) by ring.
 apply Z.div_mul. pose proof (proj1 high_scale). lia.
Qed.
End lin3e553_scan.

Module lin3e554_source.
Import lin3e530_ledger lin3e39_inst lin3e553_scan.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3 kap3K upperAmount.
Definition initialUpper ka := upperAmount ka 0.
Definition upperList ka u := ledger lam3 (kap3K ka) (initialUpper ka) u (u/2).
End lin3e554_source.

Module lin3e554_guard.
Import lin3e530_ledger lin3e525_tick lin3k_phi lin3e34_tr lin3e39_inst lin3e550_gain lin3e40_l3 lin3e514_deficit lin3e554_source lin3e525_pass
 lin3e503_direct lin3e15_inst.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastPaid lam3 kap3K inputAt.
Definition upperValue ka u j := passAt lam3 (kap3K ka) (initialUpper ka) u j.
Definition upperBand ka r := lo3K ka<=r<=M3K ka.
Definition upperTests ka u :=
 (forall j, (j<u/2)%nat -> upperBand ka (upperValue ka (u-1) j)) /\
 (forall j, (j<=u/2)%nat -> let v:=upperValue ka u j in
    upperBand ka v /\ lin3e15_ucls.LandG (lin3e15_inst.ucz3 lin3k_phi.pA) (upstairs ka) (Z.to_N v)).
Definition mergeUpper ka u :=
 merge_test (upstairs ka) (D03K ka) (upperValue ka u (u/2)).
Lemma upper_scan ka u P :
 newL P (inputAt lam3 (kap3K ka) (initialUpper ka) u) (upperList ka u)=
 ledger lam3 (kap3K ka) (initialUpper ka) (S u) (S (u/2)).
Proof.
 apply rewrite_ledger;[exact (proj1 high_scale)|pose proof (Nat.Div0.mul_div_le u 2);lia].
Qed.
Theorem scan_tests ka u :
 lin3e525_pass.tested (lin3e15_inst.ucz3 lin3k_phi.pA) (upstairs ka) (lo3K ka) (M3K ka)
    (inputAt lam3 (kap3K ka) (initialUpper ka) u) (upperList ka u) <->
 upperTests ka u.
Proof.
 unfold lin3e525_pass.tested. rewrite upper_scan. unfold upperList,ledger,tagged,upperTests,upperValue,upperBand.
 rewrite !Forall_map,!Forall_forall. replace (S u-1)%nat with u by lia.
 split;intros [A B];split;intros j J.
 - apply A. apply in_seq;lia.
 - apply B. apply in_seq;lia.
 - apply A. apply in_seq in J;lia.
 - apply B. apply in_seq in J;lia.
Qed.
Local Transparent lastPaid.
Theorem upper_merge_test ka u :
 merge_test (upstairs ka) (D03K ka)
   (lastPaid (upstairs ka) (inputAt lam3 (kap3K ka) (initialUpper ka) u) (upperList ka u)) <->
 mergeUpper ka u.
Proof.
 unfold lastPaid,upperList,mergeUpper,upperValue.
 rewrite last_ledger by (try exact (proj1 high_scale);pose proof (Nat.Div0.mul_div_le u 2);lia).
 reflexivity.
Qed.
End lin3e554_guard.

Module lin3e546_order.
Local Open Scope nat_scope.
Notation due_floor := (@lin3h17_e546_order.due_floor false).
Notation older_floor := (@lin3h17_e546_order.older_floor false).
Notation older_index := (@lin3h17_e546_order.older_index false).
Notation later_index := (@lin3h17_e546_order.later_index false).
End lin3e546_order.

Module lin3e551_read.
Import lin3e288_reserve lin3e525_tick lin3e11_inv lin3e34_tr lin3e257_budget lin3e257_forget lin3e504_hist lin3e504_update lin3e505_pay lin3e38_fin
 lin3e223_place lin3e504_band lin3e525_plan lin3e20_zone lin3e546_order lin3e544_head lin3e505_step lin3e505_clock lin3e540_touch.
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
Lemma root_visible ka Q z :
 rootShape ka Q z -> ordinary Q (visible z).
Proof.
 intros (rs & G & a & b & t & -> & _ & _ & H). rewrite visible_row. exact H.
Qed.
Definition sent ka Q z w :=
 visible w=advance ka Q (visible z) /\
 (phaseR (visible z)=3 -> rich (upperP ka) (snd (fst (fst (visible w))))).
Local Open Scope Z_scope.
Lemma root_exit ka Q rs G a b t :
 (4<=ka)%nat ->
 rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t) ->
 lastPaid (upperP ka) (atDate ka Q) rs=exitPay ka Q (length rs) /\
 0<=exitPay ka Q (length rs).
Proof.
 intros K H. destruct (read_root _ _ _ _ _ _ _ H) as [E O].
 pose proof (old_enough _ _ O) as B. change (length rs<=Q)%nat in B.
 unfold lastPaid,atDate. rewrite <-amount_at. split.
 - pose proof (last_out ka Q _ K B) as X. rewrite <-E in X. exact X.
 - rewrite <-mark_out by exact K. unfold lin3h15_e504_update.mark. rewrite written_value by lia.
   pose proof (proj1 (older_floor ka (S Q) (length rs) K)).
   pose proof (proj1 (due_band ka 0 K ltac:(lia))). unfold lo2K in *. lia.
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
Definition settled d r rs (a:option N) :=
 budgeted d r rs /\
 match a with
 | None=>True
 | Some _=>merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs)
 end.
Lemma quiet_rise d r rs G a b t :
 let P:=dP d in let z:=lvOf P (rs,G,a,b)::t in
 phaseR (visible z)<>3 -> stocked P (dM d) z -> settled d r rs a ->
 exists w, Rise P r z w /\ stocked P (dM d) w /\ tl w=t.
Proof.
 intros P z. unfold z,P. rewrite visible_row,read_stock.
 intros N H [B F]. pose proof B as [D [U L]].
 destruct a as [g|].
 - destruct b as [gf|];[contradiction|].
   destruct H as [E H]. change (G=sixGap (dP d)) in E. subst G.
   exists (lvOf (dP d) (mgS (dP d) r rs g)::t).
   split;[exact (RiseMerge d r rs g t B (conj eq_refl H) F)|].
   split;[apply give_stock|reflexivity].
   exact (proj2 (var_merge (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z r rs g t (conj eq_refl H) L F)).
 - exists (lvOf (dP d) (plS (dP d) r rs G b)::t).
   split;[exact (RisePlace d r rs G b t B H)|].
   split;[apply give_stock|reflexivity].
   exact (proj2 (var_place (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z r rs G b t H L)).
Qed.
End lin3e558_quiet.

Module lin3e506_start.
Import lin3e257_budget lin3e366_join lin3e371_drain lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition initialFields j : fields := (0,N.of_nat (j-2),None,None).
Definition reserve ka j :=
 let e:=throughD ka (depthD ka) in
 (p4 (S e)<=Z.of_nat j<=16*p4 e)%Z.
End lin3e506_start.

Module lin3e544_write.
Import lin3e34_tr lin3e223_place lin3e504_hist lin3e504_class lin3e504_update lin3e505_step lin3e505_clock lin3e525_plan lin3e259_index lin3e540_touch
 lin3e544_head.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h15_e504_hist.due.
Lemma write_out ka Q G a b rs t :
 solid (upperP ka) rs ->
 rs=writes ka Q (length rs) ->
 ordinary Q (length rs,G,a,b) ->
 rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t).
Proof.
 intros K X O. exists rs,G,a,b,t. split;[reflexivity|].
 split;[exact K|]. split;[|exact O]. pose proof (proj2 O) as E.
 change (length rs=markerAt 2 Q) in E. rewrite <-E. exact X.
Qed.
Lemma extract_update ka Q rs G a b t :
 4<=ka -> rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t) ->
 let x:=newL (upperP ka) (atDate ka Q) rs in
 x=writes ka (S Q) (S (length rs)) /\
 removelast x=writes ka (S Q) (length rs) /\
 ordinary (S Q) (lin3e505_step.advance ka Q (length rs,G,a,b)).
Proof.
 intros K H x. destruct (read_root _ _ _ _ _ _ _ H) as [E O].
 pose proof (old_enough _ _ O) as A. change (length rs<=Q) in A.
 assert (X:x=newL (upperP ka) (due ka Q) (writes ka Q (length rs))).
 { unfold x,atDate. rewrite amount_at. exact (f_equal (newL _ _) E). }
 rewrite X. split;[apply rewrite_row;assumption|]. split;[apply drop_row;assumption|].
 exact (next_ordinary _ _ _ O).
Qed.
Lemma write_place ka Q rs G b t v g u :
 let P:=upperP ka in let x:=newL P (atDate ka Q) rs in
 4<=ka -> rootShape ka Q (lvOf P (rs,G,None,b)::t) ->
 solid P x -> rootShape ka (S Q) (lvOf P (x,v,Some g,b)::u).
Proof.
 intros P x K H F. destruct (extract_update _ _ _ _ _ _ _ K H) as (E & _ & O).
 fold P x in E. assert (L:length x=S (length rs)).
 { rewrite E. unfold lin3h15_e504_class.writes. rewrite map_length,length_seq. reflexivity. }
 apply write_out;[exact F|rewrite L;exact E|rewrite L].
 exact O.
Qed.
Lemma write_drop ka Q rs G g b t v h u :
 let P:=upperP ka in let x:=newL P (atDate ka Q) rs in
 4<=ka -> rootShape ka Q (lvOf P (rs,G,Some g,b)::t) ->
 solid P x -> rootShape ka (S Q) (lvOf P (removelast x,v,None,
    match b with None=>Some h | Some _=>None end)::u).
Proof.
 intros P x K H F. destruct (extract_update _ _ _ _ _ _ _ K H) as (_ & E & O).
 fold P x in E. assert (L:length (removelast x)=length rs).
 { rewrite E. unfold lin3h15_e504_class.writes. rewrite map_length,length_seq. reflexivity. }
 apply write_out;[|rewrite L;exact E|rewrite L;destruct b;exact O].
 unfold solid in *. destruct x as [|a l];[constructor|].
 assert (B:a::l<>[]) by discriminate.
 rewrite (app_removelast_last 0%Z B) in F.
 apply Forall_app in F. exact (proj1 F).
Qed.
End lin3e544_write.

Module lin3h16_e526_test.
Import lin3e255_tick lin3h15_base lin3h15_e505_step lin3h16_e512_guard lin3h16_e513_seed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Definition descriptor ka := root ka (witness ka 0) (witness ka 0) 3.
Definition requestRow ka j := frame ka 3 (firstRow ka j).
End Line.
End lin3h16_e526_test.

Module lin3e526_test.
Local Open Scope nat_scope.
Notation descriptor := (@lin3h16_e526_test.descriptor false).
Notation requestRow := (@lin3h16_e526_test.requestRow false).
End lin3e526_test.

Module lin3e547_bounds.
Import lin3e38_fin lin3e27_geo lin3e38_k2 lin3e504_band lin3e546_gate lin3e309_factors lin3e83_law lin3e547_product lin3e547_rate lin3e42_fast
 lin3e547_unit lin3e305_room.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K.
Lemma ceiling_bounds ka : (4<=ka)%nat ->
 2^31*root_power ka<=limitMass ka<=2^36*root_power ka+startMass ka.
Proof.
 intro K. pose proof (wide_size _ (proj1 (regA_PL ka 1 ltac:(lia)))) as W.
 change (2*D02K ka<=root_power ka) in W.
 pose proof (kap_all ka 0 ltac:(lia)) as B. change (0<=kap2K ka) in B.
 assert (E:M2K ka=(root_power ka-D02K ka)/4) by reflexivity.
 assert (D:16<=D02K ka) by (unfold D02K;lia).
 pose proof (proj1 (due_band ka 0 K ltac:(lia))) as T. unfold lo2K in T.
 unfold limitMass,startMass,vL,lam2. rewrite E. lia.
Qed.
Local Opaque increase startMass limitMass root_power.
Theorem safe_date ka Q :
 (4<=ka)%nat -> 37*Z.of_nat Q+2*Z.of_nat ka+177<=pK ka ->
 rootLimit ka Q.
Proof.
 intros K H. destruct (initial_ratio ka K) as (U & V & P & L & X).
 apply full_limit. apply (proj2 (Z.mul_le_mono_pos_r _ _ _ V)).
 rewrite <-Z.mul_assoc. eapply Z.le_trans.
 - exact (Z.mul_le_mono_nonneg (increase Q) _ (startMass ka*base_power ka) _ ltac:(pose proof (lower_speed Q);
     pose proof (Z.pow_nonneg 2 (slow Q) ltac:(lia));lia) (proj2 (speed Q))
     (Z.mul_nonneg_nonneg (startMass ka) (base_power ka) ltac:(lia) ltac:(lia)) X).
 - eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_r;[lia|exact (proj1 (ceiling_bounds ka K))]].
   replace (2^31*root_power ka*base_power ka) with
     ((2^31*base_power ka)*root_power ka) by ring.
   rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[lia|].
   unfold base_power. rewrite <-!Z.pow_add_r by (unfold pK;lia).
   apply Z.pow_le_mono_r;lia.
Qed.
Theorem late_date ka Q :
 (4<=ka)%nat -> (1<=Q)%nat -> pK ka<=slow Q+2*Z.of_nat ka+162 ->
 ~rootLimit ka Q.
Proof.
 intros K D H F. apply full_limit in F.
 destruct (initial_ratio ka K) as (U & V & P & L & X).
 pose proof (lower_speed Q) as R.
 assert (A:4<=increase Q).
 { assert (4<=2^slow Q) by (change 4 with (2^2);apply Z.pow_le_mono_r;unfold slow;lia). lia. }
 assert (Y:2^37*root_power ka<=increase Q*startMass ka).
 { apply (proj2 (Z.mul_le_mono_pos_r _ _ _ V)).
   rewrite <- (Z.mul_assoc (increase Q)).
   eapply Z.le_trans;[|exact (Z.mul_le_mono_nonneg _ _ (2^(199+2*Z.of_nat ka)*root_power ka) _
      (Z.pow_nonneg 2 (slow Q) ltac:(lia)) R ltac:(apply Z.mul_nonneg_nonneg;
       [apply Z.pow_nonneg;lia|lia]) L)].
   replace (2^37*root_power ka*base_power ka) with
      ((2^37*base_power ka)*root_power ka) by ring.
   rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[lia|].
   unfold base_power. rewrite <-!Z.pow_add_r by (unfold pK,slow;lia).
   apply Z.pow_le_mono_r;lia. }
 pose proof (proj2 (ceiling_bounds ka K)). nia.
Qed.
End lin3e547_bounds.

Module lin3e311_factor.
Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e311_floor.
Local Open Scope Z_scope.
Lemma spread_floor l : 2<=l -> 8*l^3<=spread l.
Proof.
 intro L. unfold spread.
 replace (8*l^3) with (4*l*(l*(2*l))) by ring.
 apply Z.mul_le_mono_nonneg;unfold muL;nia.
Qed.
Local Opaque spread lamNext.
Theorem factor_floor P l : 2<=l ->
 2^20*(4^Z.of_nat P)^3*l^3*lamNext l^2<=factor P l.
Proof.
 intro L. unfold factor,multiplier.
 replace (4^Z.of_nat (2*P+5)) with (1024*(4^Z.of_nat P)^2).
 2:{ rewrite <- Z.pow_mul_r by lia. change 1024 with (4^5).
     rewrite <- Z.pow_add_r by lia. f_equal. lia. }
 set (x:=4^Z.of_nat P).
 replace (2^20*x^3*l^3*lamNext l^2)
   with (8*l^3*(1024*x^2*(128*x)*lamNext l^2)) by ring.
 apply Z.mul_le_mono_nonneg.
 - apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia].
 - exact (spread_floor l L).
 - apply Z.mul_nonneg_nonneg;nia.
 - apply slope_floor;nia.
Qed.
End lin3e311_factor.

Module lin3e550_scale.
Import lin3e27_geo lin3e38_k2 lin3e39_inst lin3e20_zone lin3e546_gate lin3e38_fin lin3e223_place lin3e504_band lin3e304_many lin3e547_product
 lin3e547_bounds lin3e92_crossz lin3e83_law lin3e547_unit lin3e311_kappa lin3e305_transfer lin3e305_room lin3e309_factors.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma safe_five ka Q : (5<=ka)%nat -> (Q<=199)%nat -> rootLimit ka Q.
Proof.
 intros K U. apply safe_date;[lia|].
 assert (A:7363+2*Z.of_nat ka+177<=pK ka).
 { pose proof (uK_l ka ltac:(lia)) as Y. unfold uK in Y. rewrite pK_l.
   assert (B:22640+6*Z.of_nat ka<=23*4^Z.of_nat ka).
   { clear Y. induction K as [|k K IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
   lia. }
 lia.
Qed.
Lemma safe_small ka Q : (6<=ka)%nat -> (Q<=811)%nat -> rootLimit ka Q.
Proof.
 intros K U. apply safe_date;[exact (lin3r_rules.le_4_6 _ K)|].
 assert (A:31000+2*Z.of_nat ka<=pK ka).
 { pose proof (uK_l ka ltac:(lia)) as Y. unfold uK in Y. rewrite pK_l.
   assert (B:93100+6*Z.of_nat ka<=23*4^Z.of_nat ka).
   { clear Y. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
   lia. }
 lia.
Qed.
Local Opaque limitMass.
Lemma safe_early ka Q : (4<=ka)%nat -> (Q<=47)%nat -> rootLimit ka Q.
Proof.
 intros K U. apply safe_date;[exact K|].
 assert (X:ka=4%nat \/ (5<=ka)%nat) by lia. destruct X as [->|X].
 - replace (pK 4) with 1959 by (vm_compute;reflexivity). lia.
 - pose proof (uK_l ka ltac:(lia)) as Y. unfold uK in Y. rewrite pK_l.
   assert (B:6*Z.of_nat ka+6000<=23*4^Z.of_nat ka).
   { clear Y. induction X as [|k X IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
   lia.
Qed.
Lemma root_constant ka : (4<=ka)%nat -> kapT ka 0<=row_scale ka 0.
Proof.
 intro K. destruct (initial_ratio ka K) as (P & _ & T & _).
 pose proof (proj2 (ceiling_bounds ka K)) as B.
 pose proof (proj1 (full_limit ka 1) (safe_early ka 1 K ltac:(lia))) as X.
 change (273269653501*startMass ka<=limitMass ka) in X.
 change (kap2K ka<=68317413376*root_power ka).
 assert (Y:kap2K ka<=startMass ka).
 { unfold startMass,vL,lam2. pose proof (proj1 (due_band ka 0 K ltac:(lia))).
   unfold lo2K in *. lia. }
 lia.
Qed.
Theorem second_ceiling ka : (4<=ka)%nat ->
 threshold ka 1<=2^165*root_power ka^4.
Proof.
 intro K. eapply Z.le_trans.
 - exact (threshold_bound ka 1 (next_constant ka 0 ltac:(lia) (root_constant ka K))).
 - change (2*(lam3*4^Z.of_nat (Pnx (upperP ka)))<=2^165*root_power ka^4).
   rewrite quartic_size. fold (root_power ka).
   replace (2*(lam3*(2^16*root_power ka^4))) with
      (2*lam3*2^16*root_power ka^4) by ring.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;pose proof (proj1 (initial_ratio ka K));lia|vm_compute;discriminate].
Qed.
End lin3e550_scale.

Module lin3e550_early.
Import lin3e27_geo lin3e223_place lin3e547_product lin3e549_second lin3e302_rise lin3e549_normal lin3e83_law lin3e549_curve lin3e547_unit
 lin3e305_transfer lin3e305_room lin3e309_factors lin3e550_gain lin3e311_small lin3e305_rate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque startMass root_power.
Lemma seed_scale ka E :
 (4<=ka)%nat -> 0<=E -> E+2*Z.of_nat ka+460<=pK ka ->
 2^E*(lam2^8*startMass ka)<=row_scale ka 0.
Proof.
 intros K P U. destruct (initial_ratio ka K) as (X & V & A & _ & B).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ V)).
 rewrite <-!Z.mul_assoc.
 eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_l;[unfold lam2;lia|exact B].
 - change (row_scale ka 0) with (lam2*root_power ka).
   replace (lam2*root_power ka*base_power ka) with (lam2*base_power ka*root_power ka) by ring.
   rewrite !Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[lia|].
   eapply Z.le_trans with (2^35*base_power ka);[|apply Z.mul_le_mono_nonneg_r;[lia|vm_compute;discriminate]].
   assert (J:lam2^8<=2^288) by (vm_compute;discriminate).
   eapply Z.le_trans.
   + apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;(clear;lia)|].
     apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;(clear;lia)|exact J].
   + unfold base_power. rewrite <-!Z.pow_add_r by (clear - K P U;lia). apply Z.pow_le_mono_r;(clear - U;lia).
Qed.
Local Opaque basePrice.
Theorem safe_second ka u :
 (4<=ka)%nat -> 149*Z.of_nat u+2*Z.of_nat ka+601<=pK ka -> accepts ka u.
Proof.
 intros K U.
 assert (W:2^(4+149*Z.of_nat u)*basePrice ka<=row_scale ka 1).
 { pose proof (proj1 (proj2 (proj2 (initial_ratio _ K)))) as B.
   pose proof (transfer_step ka 0 4 (lam2^8*startMass ka)
     (141+149*Z.of_nat u) (4+149*Z.of_nat u)
     ltac:(lia) ltac:(unfold lam2;lia) ltac:(lia) ltac:(change (depth_unit 0) with 1;lia)
     (seed_scale ka (141+149*Z.of_nat u) K ltac:(lia) ltac:(lia))) as A.
   pose proof (regular_transfer ka 0) as D.
   change (upward (upperP ka) lam2 4 (lam2^8*startMass ka)=1*basePrice ka) in D.
   rewrite Z.mul_1_l in D. rewrite <-D. exact A. }
 pose proof (base_positive _ K) as Y.
 refine (price_small ka 1 (u/2) u (basePrice ka) (4+149*Z.of_nat u) 148
   ltac:(lia) ltac:(lia) ltac:(lia) (proj2 high_scale) _ W).
 pose proof (Nat.Div0.mul_div_le u 2). lia.
Qed.
End lin3e550_early.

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

Module lin3e554_aged.
Import lin3e40_l3 lin3e514_deficit lin3e503_direct lin3e554_guard.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition upperPass ka u j :=
 let v:=upperValue ka u j in
 upperBand ka v /\ lin3e15_ucls.LandG (lin3e15_inst.ucz3 lin3k_phi.pA) (upstairs ka) (Z.to_N v) /\
 merge_test (upstairs ka) (D03K ka) v.
End lin3e554_aged.

Module lin3h08_path.
Import lin3e526_join lin3e526_path.
Local Open Scope nat_scope.
Definition open_upT := open_upO true.
Definition path_stopT := path_stopO true.
End lin3h08_path.

Module lin3e549_six.
Import lin3e39_inst lin3e549_normal.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3.
Lemma price_shift ka u t :
 regularPrice ka (u+t)=lam3^Z.of_nat t*regularPrice ka u.
Proof.
 unfold regularPrice. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. ring.
Qed.
End lin3e549_six.

Module lin3e558_idle.
Import lin3e38_fin lin3e223_place lin3e558_quiet.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Definition rootStock ka z := stocked (upperP ka) (M2K ka) z.
End lin3e558_idle.

Module lin3e558_pass.
Import lin3e41_tow lin3e257_div lin3e525_tick lin3e257_gate lin3e34_tr lin3e558_quiet.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid token.
Lemma carry_stock d r rs g gf w :
 enough d (lastPaid (dP d) r rs) g gf ->
 stocked (dP d) (dM d) (lvOf (dP d) (afterCarry (dP d) r rs g)::w).
Proof.
 intros (_ & _ & H & J). apply give_stock.
 change (B0of (dP d) (dM d)<=Z.of_N
   (Z.to_N (token (dP d) (lastPaid (dP d) r rs) g)-2))%Z. lia.
Qed.
End lin3e558_pass.

Module lin3e558_root.
Import lin3e257_exit lin3e41_tow lin3e257_gate lin3e255_tick lin3e257_measured lin3e505_pay lin3e525_plan lin3e540_touch lin3e504_hist.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Transparent exitR.
Lemma root_out ka Q i h k m :
 exitPay ka Q m=outR (root ka i h k) (atDate ka Q) m.
Proof. unfold atDate,lin3h15_e505_pay.exitPay. rewrite <-amount_at. unfold outR.
 refine (f_equal2 (fun l c=>exitR l c (due ka Q) m)
  (_:dlam (lowD ka 3)=dlam (root ka i h k))
  (_:dkap (lowD ka 3)=dkap (root ka i h k)));reflexivity. Qed.
Local Opaque lin3h15_e505_pay.exitPay outR.
End lin3e558_root.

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

Module lin3e697_mass.
Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e504_hist lin3e547_product.
Local Open Scope Z_scope.
Local Strategy expand [startMass limitMass].
Lemma initial_eq k : startMass k=vL lam2 (kap2K k) (due k 0%nat).
Proof. reflexivity. Qed.
Lemma final_eq k : limitMass k=vL lam2 (kap2K k) (M2K k).
Proof. reflexivity. Qed.
End lin3e697_mass.

Module lin3e525_entry.
Import lin3e20_zone lin3e223_place lin3e505_step lin3e366_join lin3e371_drain lin3e371_row lin3e370_initial lin3e506_start lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e504_age.aged lin3h15_e504_hist.due
 lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Lemma first_funds ka j : 4<=ka ->
 (p4 (S (throughD ka (depthD ka)))<=Z.of_nat j)%Z ->
 fundsAt ka 0 (initialFields j).
Proof.
 intros K J. assert (Z:10<=depthD ka) by
  (pose proof (proj1 (wideD ka)) as H;unfold upperP,Pnx in H;lia).
 exact (upper_space ka (depthD ka) j ltac:(lia) Z J).
Qed.
End lin3e525_entry.

From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3c3_marker lin3e107_cfold lin3e190_merge lin3e194_cut lin3e197_span lin3e20_asc lin3e20_zone lin3e213_contact lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e224_rear lin3e227_relay lin3e230_cost lin3e233_mark lin3e233_middle lin3e233_pass lin3e233_train lin3e233_word lin3e242_fall lin3e242_limit lin3e247_paid lin3e247_value lin3e249_guard lin3e257_budget lin3e257_gate lin3e258_forecast lin3e276_enter lin3e276_trail lin3e277_rows lin3e279_rows lin3e280_gap lin3e281_clear lin3e41_tow lin3e529_install lin3e582_path lin3e82_tok lin3e93_sweep lin3e9_inv lin3e9_ret lin3h05_origin lin3h07_young lin3h08_path lin3h09_down lin3h09_frozen lin3h09_side lin3h10_exit lin3h21_fail lin3h23_blank lin3h23_wordb lin3m2_ahalf lin3r_round lin3r_rules lin3s3_ret lin3t_round.
From L3 Require Import lin3e233_word lin3e107_cfold lin3e194_cut lin3e190_merge lin3e82_tok lin3m2_ahalf.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_gate.
From Coq Require Import Bool.
From L3 Require Import lin3b1_jump lin3s3_ret lin3e9_inv lin3e257_budget lin3e258_forecast lin3e276_trail lin3e276_enter lin3e277_rows lin3e280_gap lin3e20_asc lin3e230_cost.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e224_rear lin3e582_path lin3e227_relay lin3e529_install lin3e281_clear lin3e20_zone lin3e279_rows lin3e9_ret lin3e197_span lin3b2_rle lin3c3_marker lin3r_round lin3t_round lin3e233_middle lin3h05_origin lin3h07_young lin3h08_path lin3e233_pass lin3e233_train lin3e233_mark lin3e216_room lin3e213_train lin3h09_down lin3h09_side lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3h10_exit lin3e247_paid lin3e247_value lin3e249_guard lin3e213_contact lin3h21_fail lin3h23_wordb lin3h23_blank lin3h09_frozen lin3e242_fall lin3e242_limit.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Definition hitB_any q p b v dst l Bs s m G :=
 let I:=atOdd q s G in let f:=3+z3 q p in
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in
 lin3e233_middle.middle q I /\
 exists y X amount,
 Rep (lin3e233_word.firstOdd q I) X (N.of_nat h) /\
 amount=(B-(cellsFN F j+h))+clS (lin3e233_word.firstOdd q I) X+h+olen1 (lastObj p (paidG p))+(b-paidG p) /\
 Z.of_nat y=credit4 f v (debt5 q p I b) amount /\
 (p4 (finalSize f v)<=Z.of_nat y)%Z /\
 dst=exit4 (finalSize f v) (ls l (btoks Bs)) y 0 0inf.
Local Transparent after_any.
Theorem hit_tailB q p b v c l Bs s m G :
 scales3 q p -> scales5 (3+z3 q p) v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 after_any q p (paidG p) ([S0]^^(b-paidG p) *> lin3m2_ahalf.WOv (S v) *> 0inf) c (ls l (btoks Bs)) s m G ->
 exists dst, c -[tm]->+ dst /\ hitB_any q p b v dst l Bs s m G.
Proof.
 intros A K T (M & _ & W & Z & u & X & RX & R & -> & Balance).
 destruct (contact5 q p _ b W Z u (ls l (btoks Bs)) (lin3m2_ahalf.WOv (S v) *> 0inf) A M T R) as (Ready & Step).
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q s G) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 T)). }
 destruct (overflowB _ _ _ _ (ls l (btoks Bs)) K Band Ready) as (y & (Eq & Ge) & End).
 eexists. split;[exact (evstep_progress_trans _ _ _ _ Step (End 0))|].
 split;[exact M|].
 exists y,X,(full KE [] W u (N.to_nat Z+(b-paidG p))).
 split;[exact RX|]. split.
 - unfold full. rewrite Nat.add_assoc. exact (f_equal (fun x=>x+(b-paidG p)) Balance).
 - split;[exact Eq|]. split;[exact Ge|]. reflexivity.
Qed.
Local Opaque after_any.
Fixpoint hittenB_any ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ hitB_any (S (Pnx P)) p b v0 dst l Bs u m (Z.to_N (thirdGap P gf))
    | _::_=>hittenB_any tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Local Opaque after_any hitB_any lin3e246_phase.stoppedOdd left_labels measured_child thirdGap.
Lemma rows_hitB_any ds ss r s n l p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 crossed_any ds ss r s n l p (paidG p) ([S0]^^(b-paidG p) *> lin3m2_ahalf.WOv (S v) *> 0inf) c ->
 exists dst, c -[tm]->+ dst /\ hittenB_any ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H K B T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T).
   destruct (hit_tailB (S (Pnx (dP d))) p b v c _ _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
Theorem rows_tailB_any ds ss r s n l Rt p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (lin3m2_ahalf.WOv (S v) *> 0inf)=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->+ dst /\ hittenB_any ds ss r s n l p b v dst.
Proof.
 intros A K Band E T.
 pose proof (paidG_eq p) as U. pose proof (four_pos p) as P4.
 assert (Paid:paidG p<=b) by (clear - U P4 Band;lia).
 assert (E':mk6 *> lin3e197_span.behind (S (S p)) (paidG p) ([S0]^^(b-paidG p) *> lin3m2_ahalf.WOv (S v) *> 0inf)=den Rt 0inf).
 { rewrite <-E. unfold lin3e197_span.behind. rewrite <-zsplit.
   replace (paidG p+(b-paidG p)) with b by lia. reflexivity. }
 destruct (rows_any ds ss r s n l Rt p (paidG p) _ c A (Z.eq_le_incl _ _ (eq_sym U)) E' T)
   as (mid & Run & Rows).
 destruct (rows_hitB_any ds ss r s n l p b v mid A K Band Rows) as (dst & Path & Sent).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Path)|exact Sent].
Qed.
Local Transparent hitB_any.
Theorem restore_hitB ds ss r s n l p b v0 dst :
 let e:=finalSize (3+z3 (child_size ds) p) v0 in
 hittenB_any ds ss r s n l p b v0 dst ->
 exists y Bs, (p4 e<=Z.of_nat y)%Z /\ ge2 Bs /\
 dst=exit4 e (ls l (btoks Bs)) y 0 0inf /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 intro e. unfold e. clear e.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & Mid & a0 & X0 & amount & RepX & Am & Ya & Ge & ->).
   exists a0,Bs. refine (conj Ge (conj Y (conj eq_refl _))).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) T) as (a0 & Us & Low & Ge & Run & A).
   exists a0,(Us++Bs). split;[exact Low|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + unfold exit4 in *. rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat (v+2)) R) X).
Qed.
Local Opaque hitB_any.
Theorem exit_failB_plan n Fb R Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (lin3m2_ahalf.WOv (S v) *> 0inf)=den R 0inf ->
 shortPath d ds row t rr ->
 freeAtT n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst u x, c -[tm]->+ dst /\ carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x /\
 hittenB_any (d::ds) (row::t) rr u x (freeLeftT n Fb Q) p b v dst.
Proof.
 intros ka rr f E Size K Band Tail H F.
 destruct (path_stopT n Fb R Q d ds row t c E H F) as (mid & Path & u & x & C & Stop).
 destruct (rows_tailB_any _ _ _ _ _ _ R p b v mid Size K Band Tail Stop) as (dst & Run & Fall).
 exists dst,u,x. exact (conj (progress_trans _ _ _ _ Path Run) (conj C Fall)).
Qed.
Theorem return_hitB n Fb Q ds ss rr u x p b v c :
 let ka:=level n in let e:=finalSize (3+z3 (child_size ds) p) v in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x ->
 hittenB_any ds ss rr u x (freeLeftT n Fb Q) p b v c ->
 exists y R dst, (p4 e<=Z.of_nat y)%Z /\
 mk6 *> lin3e197_span.behind e 0 0inf=den R 0inf /\ c -[tm]->+ dst /\
 freeAtT n Fb R (S Q) (zoneT ds (cleared ds ss rr (N.of_nat y)) []) dst.
Proof.
 intros ka e Young Room Carry Fall.
 destruct (restore_hitB _ _ _ _ _ _ _ _ _ _ Fall) as (y & Bs & Low & Ge & -> & Gap).
 fold e in Low |- *.
 destruct (store_death e 0 0inf fin_blank) as (R & U).
 exists y,R.
 assert (Y:3<=y).
 { assert (E1:1<=e) by (unfold e;unfold finalSize;exact (Nat.le_trans 1 2 _ (le_S _ _ (le_n 1)) (Nat.le_add_r 2 _))).
   pose proof (compare_p4 1 e E1) as U1.
   change (4<=p4 e)%Z in U1. pose proof (Z.le_trans _ _ _ U1 Low) as U2. clear - U2. lia. }
 specialize (Gap (y-2) R (upperP ka)). rewrite <-U in Gap.
 replace (y-2+2) with y in Gap by (clear - Y;lia).
 destruct (shift_tokenT n Fb Q u x Bs y (lin3e197_span.behind e 0 0inf) R _ Young Room Carry Ge Y Gap)
   as (dst & Path & Out).
 exists dst. exact (conj Low (conj U (conj Path Out))).
Qed.
Theorem exit_fail_B n Fb Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in let e:=finalSize f v in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b (lin3m2_ahalf.WOv (S v) *> 0inf) Q (zoneT (d::ds) (row::t) []) c ->
 exists y dst, (p4 e<=Z.of_nat y)%Z /\ c -[tm]->+ dst /\
 forall g, irrFar n Fb true e g 0inf (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (N.of_nat y)) []) dst.
Proof.
 intros ka rr f e E Size K Band Young Room H (F & R & Far & Free).
 destruct (exit_failB_plan n Fb R Q d ds row t c p b v E Size K Band Far H Free)
   as (mid & u & x & Path & Carry & Fall).
 destruct (return_hitB n Fb Q _ _ _ u x p b v mid Young Room Carry Fall)
   as (y & R' & dst & Low & Keep & Move & A).
 exists y,dst.
 refine (conj Low (conj (progress_trans _ _ _ _ Path Move) _)).
 intro g. apply (irr_blank n Fb true e 0 g). refine (conj fin_blank _).
 exists R'. exact (conj Keep A).
Qed.
Lemma final_size f v : finalSize f v=2+v+f.
Proof. unfold finalSize. lia. Qed.

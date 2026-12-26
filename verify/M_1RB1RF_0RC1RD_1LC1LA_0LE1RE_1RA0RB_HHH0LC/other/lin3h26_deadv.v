From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3c3_marker lin3d25_train lin3d27_death lin3e107_cfold lin3e136_fs lin3e13_turn lin3e197_span lin3e20_asc lin3e20_zone lin3e213_train lin3e221_loop lin3e223_place lin3e224_rear lin3e227_relay lin3e230_cost lin3e233_mark lin3e233_middle lin3e233_train lin3e247_value lin3e249_guard lin3e257_budget lin3e257_gate lin3e258_forecast lin3e25_body lin3e276_enter lin3e276_trail lin3e277_rows lin3e279_rows lin3e280_gap lin3e281_clear lin3e41_tow lin3e44_reach lin3e51_wake lin3e529_install lin3e52_even lin3e582_path lin3e82_tok lin3e82_word lin3e93_sweep lin3e9_inv lin3e9_ret lin3f07_parent lin3h05_origin lin3h07_all lin3h07_young lin3h08_path lin3h09_down lin3h09_side lin3h10_exit lin3h25_dead lin3r_round lin3r_rules lin3s3_ret lin3w_wipe.
From L3 Require Import lin3e107_cfold lin3e82_tok lin3e82_word lin3d25_train.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_gate.
From Coq Require Import Bool.
From L3 Require Import lin3s3_ret lin3e9_inv lin3e257_budget lin3e258_forecast lin3e276_trail lin3e276_enter lin3e277_rows lin3e280_gap lin3e20_asc lin3e230_cost.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e224_rear lin3e582_path lin3e227_relay lin3e529_install lin3e281_clear lin3e20_zone lin3e279_rows lin3e9_ret lin3e197_span lin3b2_rle lin3c3_marker lin3r_round lin3e233_middle lin3e13_turn lin3e25_body lin3h05_origin lin3h07_young lin3h07_all lin3h08_path lin3e233_train lin3e233_mark lin3e213_train lin3h09_down lin3h09_side lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3h10_exit lin3e247_value lin3e249_guard lin3e52_even lin3e51_wake lin3d27_death lin3h25_dead.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma vend_even z V : bres V=2 -> (0<=V+2)%Z ->
 vend (KE,[],z,V) true 0=Some (KV,[],3+z,(64*V+80-Z.of_N 0)%Z).
Proof.
 intros B L.
 assert (E:(0<=?lval [] z V)%Z=true).
 { apply Z.leb_le. unfold lval. rewrite B. change (hv []) with 0%Z. lia. }
 unfold vend. cbv beta iota zeta. rewrite B,E. reflexivity.
Qed.
Definition sizeT q p v := 3+(S v+(3+z3 q p)).
Definition hitT_any q p (b:nat) v dst l Bs (s m G:N) :=
 exists w, dst=lin3w_wipe.CHr (ls l (btoks Bs)) [] (repeat Tp (S w)) (lin3e52_even.fzV (sizeT q p v) 0inf).
Theorem hit_tailT q p b v c l Bs s m G :
 scales3 q p -> scales5 (3+z3 q p) v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 after_any q p (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf)) c (ls l (btoks Bs)) s m G ->
 exists dst, c -[tm]->+ dst /\ hitT_any q p b v dst l Bs s m G.
Proof.
 intros A K T H.
 destruct (cross_dead q p b v c l Bs s m G A K T H) as (B & last & Run & (R & U & X & n & L & E & M & ->)).
 set (f:=3+z3 q p) in *. set (V:=trainOut f (S v) (debt5 q p (atOdd q s G) b)) in *. clearbody V.
 pose proof (four_pos 0) as P0.
 assert (RX:Rep (KE,[],S v+f,V) X 2).
 { split;[intro F;rewrite F in L;cbn in L;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh. change (hv []) with 0%Z. lia. }
 pose proof (lin3e107_cfold.vendC_ok _ _ _ _ (vend_even (S v+f) V R ltac:(lia))) as St.
 destruct (lin3e136_fs.freeze_V_blank _ _ _ (3+(S v+f)) _ ltac:(lia) St ltac:(lia) X 2%N RX (ls l (btoks Bs)) [] n)
   as (Zc & Fr & Eq).
 destruct Zc as [|w];[exfalso;lia|].
 eexists. split;[exact (evstep_progress_trans _ _ _ _ Run Fr)|]. exists w. reflexivity.
Qed.
Fixpoint hittenT_any ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ hitT_any (S (Pnx P)) p b v0 dst l Bs u m (Z.to_N (thirdGap P gf))
    | _::_=>hittenT_any tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Local Opaque after_any hitT_any lin3e246_phase.stoppedOdd left_labels measured_child thirdGap.
Lemma rows_hitT_any ds ss r s n l p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 crossed_any ds ss r s n l p (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf)) c ->
 exists dst, c -[tm]->+ dst /\ hittenT_any ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H K B T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T).
   destruct (hit_tailT (S (Pnx (dP d))) p b v c _ _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
Theorem rows_tailT_any ds ss r s n l Rt p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (trainR (dts (S v)) (Ddeath *> 0inf))=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->+ dst /\ hittenT_any ds ss r s n l p b v dst.
Proof.
 intros A K Band E T.
 pose proof (paidG_eq p) as U. pose proof (four_pos p) as P4.
 assert (Paid:paidG p<=b) by (clear - U P4 Band;lia).
 assert (E':mk6 *> lin3e197_span.behind (S (S p)) (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf))=den Rt 0inf).
 { rewrite <-E. unfold lin3e197_span.behind. rewrite <-zsplit.
   replace (paidG p+(b-paidG p)) with b by lia. reflexivity. }
 destruct (rows_any ds ss r s n l Rt p (paidG p) _ c A (Z.eq_le_incl _ _ (eq_sym U)) E' T)
   as (mid & Run & Rows).
 destruct (rows_hitT_any ds ss r s n l p b v mid A K Band Rows) as (dst & Path & Sent).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Path)|exact Sent].
Qed.
Local Transparent hitT_any.
Theorem restore_hitT ds ss r s n l p b v0 dst :
 hittenT_any ds ss r s n l p b v0 dst ->
 exists w Bs, ge2 Bs /\
 dst=lin3w_wipe.CHr (ls l (btoks Bs)) [] (repeat Tp (S w)) (lin3e52_even.fzV (sizeT (child_size ds) p v0) 0inf) /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & w & ->).
   exists w,Bs. refine (conj Y (conj eq_refl _)).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) T) as (w & Us & Ge & Run & A).
   exists w,(Us++Bs).
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat (v+2)) R) X).
Qed.
Local Opaque hitT_any.
Theorem exit_failT_plan n Fb R Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (trainR (dts (S v)) (Ddeath *> 0inf))=den R 0inf ->
 shortPath d ds row t rr ->
 freeAtT n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst u x, c -[tm]->+ dst /\ carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x /\
 hittenT_any (d::ds) (row::t) rr u x (freeLeftT n Fb Q) p b v dst.
Proof.
 intros ka rr f E Size K Band Tail H F.
 destruct (path_stopT n Fb R Q d ds row t c E H F) as (mid & Path & u & x & C & Stop).
 destruct (rows_tailT_any _ _ _ _ _ _ R p b v mid Size K Band Tail Stop) as (dst & Run & Fall).
 exists dst,u,x. exact (conj (progress_trans _ _ _ _ Path Run) (conj C Fall)).
Qed.
Theorem exit_fail_T n Fb Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b (trainR (dts (S v)) (Ddeath *> 0inf)) Q (zoneT (d::ds) (row::t) []) c ->
 exists w R dst, c -[tm]->+ dst /\
 lin3e52_even.fzV (sizeT (child_size (d::ds)) p v) 0inf=den R 0inf /\
 freeAtT n Fb R (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (N.of_nat (w+2))) []) dst.
Proof.
 intros ka rr f E Size K Band Young Room H (F & R & Far & Free).
 destruct (exit_failT_plan n Fb R Q d ds row t c p b v E Size K Band Far H Free)
   as (mid & u & x & Path & Carry & Fall).
 destruct (restore_hitT _ _ _ _ _ _ _ _ _ _ Fall) as (w & Bs & Ge & -> & Gap).
 set (q':=sizeT (child_size (d::ds)) p v) in *.
 assert (Z1:Fin (lin3e52_even.fzV q' 0inf)) by exact (lin3f07_parent.Fin_endTail (KV,[],q',0%Z)).
 destruct Z1 as (R' & U).
 exists w,R'.
 specialize (Gap w R' (upperP ka)). rewrite <-U in Gap.
 rewrite <-(lin3e13_turn.rs_tl0_rep w (lin3e52_even.fzV q' 0inf)) in Gap.
 destruct (shift_roomO true n Fb Q u x Bs (repeat Tp (S w)) (lin3e52_even.fzV q' 0inf) R' _
    Young Room Carry Ge eq_refl Gap) as (last & Move & A).
 exists last. rewrite left_true,free_true in *.
 exact (conj (progress_trans _ _ _ _ Path Move) (conj U A)).
Qed.
Theorem exit_fail_K1 n Fb Q d ds row t c p b v g :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat (S b)<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 irrFar n Fb true (S (S p)) b (rs [T1;T0] (lin3e197_span.behind (S v) g 0inf)) Q (zoneT (d::ds) (row::t) []) c ->
 exists w R dst, c -[tm]->+ dst /\
 lin3e52_even.fzV (sizeT (child_size (d::ds)) p v) 0inf=den R 0inf /\
 freeAtT n Fb R (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (N.of_nat (w+2))) []) dst.
Proof.
 intros ka rr f E Size K Band Young Room H Far.
 pose proof (irr_dead _ _ _ _ _ _ _ _ _ Far) as Far2.
 rewrite (death_dts (S v) g 0inf ltac:(destruct K as ((V10 & _) & _);lia)),lin3e44_reach.zeros_blank in Far2.
 exact (exit_fail_T n Fb Q d ds row t c p (S b) v E Size K Band Young Room H Far2).
Qed.
Lemma sizeT_eq q p v : sizeT q p v=(2+v+(3+z3 q p))+2.
Proof. unfold sizeT. lia. Qed.

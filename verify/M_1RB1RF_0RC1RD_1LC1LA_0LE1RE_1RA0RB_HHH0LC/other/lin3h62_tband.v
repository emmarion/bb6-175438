From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3c3_marker lin3d25_train lin3d27_death lin3e107_cfold lin3e116_abs lin3e136_fs lin3e13_turn lin3e190_merge lin3e194_cut lin3e197_span lin3e20_asc lin3e20_zone lin3e213_contact lin3e213_train lin3e214_end lin3e216_room lin3e221_loop lin3e223_place lin3e227_relay lin3e229_hit lin3e230_cost lin3e233_mark lin3e233_middle lin3e233_pass lin3e233_train lin3e233_word lin3e239_cells lin3e247_paid lin3e247_value lin3e249_guard lin3e257_budget lin3e257_gate lin3e258_forecast lin3e25_body lin3e276_enter lin3e276_trail lin3e277_rows lin3e279_rows lin3e280_gap lin3e281_clear lin3e351_mass lin3e38_lvk lin3e41_tow lin3e42_fast lin3e44_reach lin3e51_wake lin3e529_amount lin3e529_install lin3e52_even lin3e582_path lin3e626_kind lin3e82_tok lin3e82_word lin3e93_sweep lin3e9_inv lin3e9_ret lin3f07_parent lin3h05_origin lin3h07_all lin3h08_path lin3h09_down lin3h09_side lin3h10_exit lin3h12_token lin3h25_dead lin3h26_deadv lin3h61_kind lin3r_round lin3r_rules lin3s3_ret lin3t_round lin3w_wipe.
From L3 Require Import lin3e214_end lin3e233_word lin3e107_cfold lin3e194_cut lin3e190_merge lin3e82_tok lin3e82_word lin3d25_train.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_gate.
From Coq Require Import Bool.
From L3 Require Import lin3b1_jump lin3s3_ret lin3e9_inv lin3e257_budget lin3e258_forecast lin3e276_trail lin3e276_enter lin3e277_rows lin3e280_gap lin3e20_asc.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e227_relay lin3e529_install lin3e281_clear lin3e20_zone lin3e279_rows lin3e9_ret lin3e197_span lin3b2_rle lin3c3_marker lin3r_round lin3t_round lin3e233_middle lin3e13_turn lin3e25_body lin3h05_origin lin3h07_all lin3h08_path lin3e233_pass lin3e233_train lin3e233_mark lin3e216_room lin3e213_train lin3e38_lvk lin3h09_down lin3h09_side lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3h10_exit lin3e247_paid lin3e247_value lin3e249_guard lin3e52_even lin3e213_contact lin3e42_fast lin3e229_hit lin3e230_cost lin3e529_amount lin3e582_path lin3h12_token lin3e351_mass lin3e239_cells lin3h25_dead lin3h26_deadv lin3h61_kind lin3e626_kind lin3d27_death lin3e51_wake.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Definition hitT2 q p (b:nat) v dst l Bs (s m G:N) :=
 let I:=atOdd q s G in let f:=3+z3 q p in
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in
 let V:=trainOut f (S v) (debt5 q p I b) in
 lin3e233_middle.middle q I /\
 exists w X amount,
 Rep (lin3e233_word.firstOdd q I) X (N.of_nat h) /\
 amount=(B-(cellsFN F j+h))+clS (lin3e233_word.firstOdd q I) X+h+olen1 (lastObj p (paidG p))+(b-paidG p) /\
 (Z.of_nat (S w)+4*Z.of_nat (sizeT q p v)=Z.of_nat (amount+trainMass (S v)+length (endc true))+64*V+80)%Z /\
 dst=lin3w_wipe.CHr (ls l (btoks Bs)) [] (repeat Tp (S w)) (lin3e52_even.fzV (sizeT q p v) 0inf).
Local Transparent after_any.
Theorem hit_tailT2 q p b v c l Bs s m G :
 scales3 q p -> scales5 (3+z3 q p) v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 after_any q p (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf)) c (ls l (btoks Bs)) s m G ->
 exists dst, c -[tm]->+ dst /\ hitT2 q p b v dst l Bs s m G.
Proof.
 intros A K T (M & _ & W & Z & u & X0 & RX0 & R0 & -> & Balance).
 destruct (contact5 q p _ b W Z u (ls l (btoks Bs)) (trainR (dts (S v)) (Ddeath *> 0inf)) A M T R0) as (Ready & Step).
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q s G) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 T)). }
 set (f:=3+z3 q p) in *. change (size5 q p) with f in *.
 assert (K0:=K). destruct K0 as ((V10 & Flo & Fhi) & Big). destruct Band as (Lo & _).
 pose proof (p4_lin f ltac:(lia)) as Lf. rewrite <-p4_eq in Lf.
 pose proof (p4_lin v ltac:(lia)) as Lv. rewrite <-p4_eq in Lv.
 pose proof (four_pos v) as Pv. pose proof (gapZ v) as Gz. rewrite !fourS in Gz.
 assert (Inv:PairInv f (S v) (debt5 q p (atOdd q s G) b) (full KE [] W u (N.to_nat Z+(b-paid4 p))) (ls l (btoks Bs)) (Ddeath *> 0inf)
   (point f (debt5 q p (atOdd q s G) b) (full KE [] W u (N.to_nat Z+(b-paid4 p))) (ls l (btoks Bs)) (trainR (dts (S v)) (Ddeath *> 0inf)))).
 { split;[|split;[exact Ready|reflexivity]]. split;[lia|]. rewrite fourS. lia. }
 destruct (across_train _ _ _ _ _ _ _ Inv ltac:(lia)) as (mid & last & R1 & _ & R2 & Tail).
 pose proof (evstep_trans _ _ _ _ Step (evstep_trans _ _ _ _ R1 R2)) as Run.
 destruct Tail as (R & U & X & n & L & E & Mm & ->).
 set (V:=trainOut f (S v) (debt5 q p (atOdd q s G) b)) in *.
 pose proof (four_pos 0) as P0.
 assert (RX:Rep (KE,[],S v+f,V) X 2).
 { split;[intro F;rewrite F in L;cbn in L;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh. change (hv []) with 0%Z. lia. }
 pose proof (lin3e107_cfold.vendC_ok _ _ _ _ (vend_even (S v+f) V R ltac:(lia))) as St.
 destruct (lin3e136_fs.freeze_V_blank _ _ _ (3+(S v+f)) _ ltac:(lia) St ltac:(lia) X 2%N RX (ls l (btoks Bs)) [] n)
   as (Zc & Fr & Eq).
 destruct Zc as [|w];[exfalso;lia|].
 eexists. split;[exact (evstep_progress_trans _ _ _ _ Run Fr)|].
 split;[exact M|]. exists w,X0,(full KE [] W u (N.to_nat Z+(b-paidG p))).
 split;[exact RX0|]. split.
 { unfold full. rewrite Nat.add_assoc. exact (f_equal (fun x=>x+(b-paidG p)) Balance). }
 split;[|reflexivity].
 change (clS (KE,[],S v+f,V) X) with (cl KE [] X) in Eq.
 change (paid4 p) with (paidG p) in Mm.
 unfold sizeT. fold f. clear - Eq Mm. lia.
Qed.
Local Opaque after_any.
Lemma tband_num a F I V amt tm len q' tok :
 (1048576<=a -> 1024*a<=F -> F<=3*I -> 16*I<=31*F -> 15*V=60*a*(I+2)-128*a*a-22 ->
 0<=amt<=9000*F -> 0<=tm<=16*a+4*q' -> 0<=len<=100 -> 0<=q' -> 100*q'<=a+F+400 ->
 tok+4*q'=amt+tm+len+64*V+80 -> 64*(a*F)<=tok+1 /\ tok+1<=704*(a*F))%Z.
Proof.
 intros A B C D E Am Tm Ln Q0 Q T.
 assert (X1:(a*F<=a*(3*I))%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X2:(a*(16*I)<=a*(31*F))%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X3:(a*(1024*a)<=a*F)%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X4:(1048576*F<=a*F)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (X5:(0<=a*a)%Z) by (apply Z.mul_nonneg_nonneg;lia).
 assert (E':(15*V=60*(a*I)+120*a-128*(a*a)-22)%Z) by (rewrite E;ring).
 replace (a*(3*I))%Z with (3*(a*I))%Z in X1 by ring.
 replace (a*(16*I))%Z with (16*(a*I))%Z in X2 by ring.
 replace (a*(31*F))%Z with (31*(a*F))%Z in X2 by ring.
 replace (a*(1024*a))%Z with (1024*(a*a))%Z in X3 by ring.
 clear E. revert X1 X2 X3 X4 X5 E'. generalize (a*F)%Z,(a*I)%Z,(a*a)%Z. intros x y z X1 X2 X3 X4 X5 E. lia.
Qed.
Lemma trainMass_le p : (Z.of_nat (trainMass p)<=4*p4 p+4*Z.of_nat p)%Z.
Proof.
 induction p as [|p IH];[cbn;lia|].
 rewrite trainMassS,!Nat2Z.inj_add,gapZ,!fourS. pose proof (four_pos p). lia.
Qed.
Definition bandT z (w:nat) := (p4 (z+3)<=Z.of_nat w<=11*p4 (z+3))%Z.
Local Transparent hitT2.
Lemma hitT_upper P x g gf p b v dst l Bs u m :
 let q:=S (Pnx P) in let f:=3+z3 q p in
 RegA P -> (4*x<=4^Z.of_nat P)%Z -> (0<=hitValue P x (Z.of_N g))%Z -> (thirdGap P gf<=p4 q)%Z ->
 measured_child P x g u m ->
 scales3 q p -> scales5 f v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 hitT2 q p b v dst l Bs u m (Z.to_N (thirdGap P gf)) ->
 exists w, bandT (v+f) (w+2) /\
 dst=lin3w_wipe.CHr (ls l (btoks Bs)) [] (repeat Tp (S w)) (lin3e52_even.fzV (sizeT q p v) 0inf).
Proof.
 intros q f R Xb Hit Gap Meas A K T (M & w & X & amount & RX & Am & Eq & ->).
 exists w. split;[|reflexivity].
 pose proof (stop_cap _ _ _ _ _ _ R Xb Hit Meas Gap) as Cap. cbv zeta in Cap. fold q in Cap.
 destruct (stop_numbers P x g gf u m Meas) as [_ E]. fold q in E. rewrite <-E in Cap.
 pose proof (fits_stop (FO q t1) u (N.to_nat m) (N.to_nat (Z.to_N (thirdGap P gf))) (or_intror eq_refl) (proj1 Meas)) as Fit.
 cbv zeta in Fit.
 pose proof (object_bound q p _ X _ (paidG p) A RX) as Ob.
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q u (Z.to_N (thirdGap P gf))) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b A M (proj2 T)). }
 change (size5 q p) with f in Band.
 assert (E2:p4 f=(64*p4 (z3 q p))%Z).
 { change (p4 (S (S (S (z3 q p))))=64*p4 (z3 q p))%Z. rewrite !fourS. ring. }
 pose proof (compare_p4 q (z3 q p) ltac:(unfold z3;lia)) as C1.
 pose proof (compare_p4 p (z3 q p) ltac:(unfold z3;lia)) as C2.
 pose proof (four_pos q). pose proof (four_pos (z3 q p)). pose proof (paidG_eq p) as PG.
 assert (S1:(0<=Z.of_nat amount<=9000*p4 f)%Z) by lia.
 fold f in Eq. unfold trainOut in Eq.
 pose proof (trv_formula (S v) (value f (debt5 q p (atOdd q u (Z.to_N (thirdGap P gf))) b))) as TF.
 rewrite fourS in TF.
 destruct K as ((V10 & Flo & Fhi) & Big). destruct Band as (Lo & Hi).
 pose proof (trainMass_le (S v)) as TM. rewrite fourS in TM.
 pose proof (p4_lin f ltac:(lia)) as Lf. rewrite <-p4_eq in Lf.
 pose proof (p4_lin v ltac:(lia)) as Lv. rewrite <-p4_eq in Lv.
 pose proof (compare_p4 10 v V10) as C10. change (p4 10) with 1048576%Z in C10.
 unfold bandT. replace (v+f+3) with (S (S (S (v+f)))) by lia. rewrite !fourS,p4plus.
 assert (LN:length (endc true)<=100) by (cbn;lia).
 unfold sizeT in Eq. fold f in Eq.
 pose proof (tband_num (p4 v) (p4 f) _ (lin3e116_abs.trv (S v) (value f (debt5 q p (atOdd q u (Z.to_N (thirdGap P gf))) b))) (Z.of_nat amount) (Z.of_nat (trainMass (S v))) (Z.of_nat (length (endc true)))
   (Z.of_nat (3+(S v+f))) (Z.of_nat (S w)) C10 Big Lo Hi ltac:(rewrite TF;ring)) as N.
 clear - N TF S1 TM LN Lf Lv Eq. lia.
Qed.
Local Opaque hitT2.
Fixpoint hittenT2 ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ hitT2 (S (Pnx P)) p b v0 dst l Bs u m (Z.to_N (thirdGap P gf))
    | _::_=>hittenT2 tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Local Opaque after_any hitT2 lin3e246_phase.stoppedOdd left_labels measured_child thirdGap.
Lemma rows_hitT2 ds ss r s n l p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 crossed_any ds ss r s n l p (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf)) c ->
 exists dst, c -[tm]->+ dst /\ hittenT2 ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H K B T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T).
   destruct (hit_tailT2 (S (Pnx (dP d))) p b v c _ _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H K B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
Theorem rows_tailT2 ds ss r s n l Rt p b v c :
 scales3 (child_size ds) p -> scales5 (3+z3 (child_size ds) p) v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z ->
 mk6 *> lin3e197_span.behind (S (S p)) b (trainR (dts (S v)) (Ddeath *> 0inf))=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->+ dst /\ hittenT2 ds ss r s n l p b v dst.
Proof.
 intros A K Band E T.
 pose proof (paidG_eq p) as U. pose proof (four_pos p) as P4.
 assert (Paid:paidG p<=b) by (clear - U P4 Band;lia).
 assert (E':mk6 *> lin3e197_span.behind (S (S p)) (paidG p) ([S0]^^(b-paidG p) *> trainR (dts (S v)) (Ddeath *> 0inf))=den Rt 0inf).
 { rewrite <-E. unfold lin3e197_span.behind. rewrite <-zsplit.
   replace (paidG p+(b-paidG p)) with b by lia. reflexivity. }
 destruct (rows_any ds ss r s n l Rt p (paidG p) _ c A (Z.eq_le_incl _ _ (eq_sym U)) E' T)
   as (mid & Run & Rows).
 destruct (rows_hitT2 ds ss r s n l p b v mid A K Band Rows) as (dst & Path & Sent).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Path)|exact Sent].
Qed.
Theorem restore_hitT2 ds : forall ss r s n l p b v0 dst,
 let f:=3+z3 (child_size ds) p in
 scales3 (child_size ds) p -> scales5 f v0 ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z -> capT ds ss r ->
 hittenT2 ds ss r s n l p b v0 dst ->
 exists w Bs, bandT (v0+f) (w+2) /\ ge2 Bs /\
 dst=lin3w_wipe.CHr (ls l (btoks Bs)) [] (repeat Tp (S w)) (lin3e52_even.fzV (sizeT (child_size ds) p v0) 0inf) /\
 forall v R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 induction ds as [|d t IH];intros ss r s n l p b v0 dst f A K Bd Cap T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f0 t].
 - destruct T as (-> & Hb). destruct Cap as (R0 & Xb & Hit & Gap).
   cbn [child_size] in *.
   destruct (hitT_upper _ _ _ _ p b v0 dst l Bs a m R0 Xb Hit Gap M A K Bd Hb) as (w & Band & ->).
   exists w,Bs. refine (conj Band (conj Y (conj eq_refl _))).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) p b v0 dst A K Bd Cap T) as (w & Us & Band & Ge & Run & A1).
   exists w,(Us++Bs). split;[exact Band|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A1 v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f0::t) z r' (N.of_nat (v+2)) R) X).
Qed.
Theorem exit_fail_T2 n Fb Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr -> capT (d::ds) (row::t) rr ->
 irrFar n Fb true (S (S p)) b (trainR (dts (S v)) (Ddeath *> 0inf)) Q (zoneT (d::ds) (row::t) []) c ->
 exists w dst, bandT (v+f) (w+2) /\ c -[tm]->+ dst /\
 farK n Fb FrozenV (2+v+f) (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (N.of_nat (w+2))) []) dst.
Proof.
 intros ka rr f E Size K Band Young Room H Cap (F & R & Far & Free).
 destruct (path_stopT n Fb R Q d ds row t c E H Free) as (mid0 & Path0 & u & x & Carry & Stop).
 destruct (rows_tailT2 _ _ _ _ _ _ R p b v mid0 Size K Band Far Stop) as (mid & Run0 & Fall).
 pose proof (progress_trans _ _ _ _ Path0 Run0) as Path.
 destruct (restore_hitT2 _ _ _ _ _ _ _ _ _ _ Size K Band Cap Fall) as (w & Bs & Bd & Ge & -> & Gap).
 fold f in Bd.
 set (q':=sizeT (child_size (d::ds)) p v) in *.
 assert (Z1:Fin (lin3e52_even.fzV q' 0inf)) by exact (lin3f07_parent.Fin_endTail (KV,[],q',0%Z)).
 destruct Z1 as (R' & U).
 exists w.
 specialize (Gap w R' (upperP ka)). rewrite <-U in Gap.
 rewrite <-(lin3e13_turn.rs_tl0_rep w (lin3e52_even.fzV q' 0inf)) in Gap.
 destruct (shift_roomO true n Fb Q u x Bs (repeat Tp (S w)) (lin3e52_even.fzV q' 0inf) R' _
    Young Room Carry Ge eq_refl Gap) as (last & Move & A).
 exists last. rewrite left_true,free_true in *.
 refine (conj Bd (conj (progress_trans _ _ _ _ Path Move) _)).
 apply free_violet with (R:=R');[|exact A].
 rewrite <-U. unfold q'. rewrite sizeT_eq. fold f. reflexivity.
Qed.
Theorem exit_fail_K1b n Fb Q d ds row t c p b v g :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat (S b)<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr -> capT (d::ds) (row::t) rr ->
 irrFar n Fb true (S (S p)) b (rs [T1;T0] (lin3e197_span.behind (S v) g 0inf)) Q (zoneT (d::ds) (row::t) []) c ->
 exists w dst, bandT (v+f) (w+2) /\ c -[tm]->+ dst /\
 farK n Fb FrozenV (2+v+f) (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr (N.of_nat (w+2))) []) dst.
Proof.
 intros ka rr f E Size K Band Young Room H Cap Far.
 pose proof (irr_dead _ _ _ _ _ _ _ _ _ Far) as Far2.
 rewrite (death_dts (S v) g 0inf ltac:(destruct K as ((V10 & _) & _);lia)),lin3e44_reach.zeros_blank in Far2.
 exact (exit_fail_T2 n Fb Q d ds row t c p (S b) v E Size K Band Young Room H Cap Far2).
Qed.

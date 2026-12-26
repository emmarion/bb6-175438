From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3e13_turn lin3e20_asc lin3e20_zone lin3e213_contact lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e224_rear lin3e227_relay lin3e229_hit lin3e230_cost lin3e233_mark lin3e233_middle lin3e233_train lin3e234_fall lin3e239_cells lin3e247_paid lin3e247_value lin3e249_guard lin3e249_room lin3e250_token lin3e257_budget lin3e258_forecast lin3e25_body lin3e275_amount lin3e276_enter lin3e279_rows lin3e280_gap lin3e281_clear lin3e351_mass lin3e41_tow lin3e42_fast lin3e529_amount lin3e529_install lin3e52_even lin3e582_path lin3e93_sweep lin3e9_inv lin3e9_ret lin3h05_origin lin3h07_all lin3h07_young lin3h08_back lin3h09_down lin3h09_side lin3h12_token lin3h21_fail lin3h23_blank lin3h25_all lin3m2_ahalf lin3r_round lin3r_rules lin3s3_ret lin3t_round.
From L3 Require Import lin3m2_ahalf.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From Coq Require Import Bool.
From L3 Require Import lin3b1_jump lin3s3_ret lin3e9_inv lin3e257_budget lin3e258_forecast lin3e276_enter lin3e280_gap lin3e20_asc.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e224_rear lin3e227_relay lin3e529_install lin3e281_clear lin3e20_zone lin3e279_rows lin3e9_ret lin3b2_rle lin3r_round lin3t_round lin3e233_middle lin3e13_turn lin3e234_fall lin3e25_body lin3h05_origin lin3h07_young lin3h07_all lin3h08_back lin3e233_train lin3e233_mark lin3e216_room lin3e213_train lin3h09_down lin3h09_side lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e247_paid lin3e247_value lin3e249_guard lin3e249_room lin3e52_even lin3e213_contact lin3e42_fast lin3e229_hit lin3e230_cost lin3e529_amount lin3h23_blank lin3h25_all lin3e582_path lin3h21_fail lin3e250_token lin3e275_amount lin3h12_token lin3e351_mass lin3e239_cells.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Definition bandV z (a:N) := (p4 z<=Z.of_N (a-2) /\ Z.of_N a<=64*p4 z)%Z.
Lemma hit_upper P x g gf p b v dst l Bs u m :
 let q:=S (Pnx P) in let f:=3+z3 q p in
 RegA P -> (4*x<=4^Z.of_nat P)%Z -> (0<=hitValue P x (Z.of_N g))%Z -> (thirdGap P gf<=p4 q)%Z ->
 measured_child P x g u m ->
 scales3 q p -> scales5 f v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 hit_any q p b v dst l Bs u m (Z.to_N (thirdGap P gf)) ->
 exists a, (2<=a)%N /\ bandV (v+f) a /\ dst=overflow3 l Bs (final5 (v+f)) a 0 0inf.
Proof.
 intros q f R Xb Hit Gap Meas A K T (M & a & X & amount & RX & Am & Ya & Ge & ->).
 exists a. split;[exact Ge|]. split;[|reflexivity].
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
 assert (S1:(Z.of_nat amount<=9000*p4 f)%Z) by lia.
 split.
 - exact (token5_large f v _ _ a K Band Ya).
 - exact (token5_upper f v _ _ a K Band S1 Ya).
Qed.
Local Opaque hit_any.
Local Opaque lin3e246_phase.stoppedOdd lin3e276_trail.left_labels measured_child thirdGap.
Theorem restore_hit2 ds : forall ss r s n l p b v0 dst,
 let f:=3+z3 (child_size ds) p in
 scales3 (child_size ds) p -> scales5 f v0 ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z -> capT ds ss r ->
 hitten_any ds ss r s n l p b v0 dst ->
 exists a Bs, (2<=a)%N /\ bandV (v0+f) a /\ ge2 Bs /\
 dst=overflow3 l Bs (final5 (v0+f)) a 0 0inf /\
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
   destruct (hit_upper _ _ _ _ p b v0 dst l Bs a m R0 Xb Hit Gap M A K Bd Hb) as (a0 & Low & Band & ->).
   exists a0,Bs. refine (conj Low (conj Band (conj Y (conj eq_refl _)))).
   intros v R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) p b v0 dst A K Bd Cap T) as (a0 & Us & Low & Band & Ge & Run & A1).
   exists a0,(Us++Bs). split;[exact Low|]. split;[exact Band|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + unfold overflow3 in *. rewrite btoks_app,ls_app3. exact Run.
   + intros v R P. rewrite lin3e9_ret.gapsR_app,(A1 v R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f0::t) z r' (N.of_nat (v+2)) R) X).
Qed.
Theorem return_hit2 n Fb Q ds ss rr u x p b v c :
 let ka:=level n in let f:=3+z3 (child_size ds) p in let f':=final5 (v+f) in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 scales3 (child_size ds) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size ds) p))%Z -> capT ds ss rr ->
 carryData ka (17+8*Q+8) (S (S (2+2*Q))) u x ->
 hitten_any ds ss rr u x (freeLeftT n Fb Q) p b v c ->
 exists a R dst, (2<=a)%N /\ bandV (v+f) a /\
 lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf=den R 0inf /\ c -[tm]->+ dst /\
 freeAtT n Fb R (S Q) (zoneT ds (cleared ds ss rr a) []) dst.
Proof.
 intros ka f f' Young Room A K Bd Cap Carry Fall.
 destruct (restore_hit2 _ _ _ _ _ _ _ _ _ _ A K Bd Cap Fall) as (a & Bs & Low & Band & Ge & -> & Gap).
 fold f in Gap,Band |- *. fold f' in Gap |- *.
 assert (Z1:Fin (lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf)).
 { apply Fin_app. apply Fin_pow. exact fin_blank. }
 destruct Z1 as (R & U).
 exists a,R.
 specialize (Gap (N.to_nat a-2) R (upperP ka)). rewrite <-U in Gap.
 rewrite <-(lin3e13_turn.rs_tl0_rep (N.to_nat a-2) (lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf)) in Gap.
 replace (N.of_nat (N.to_nat a-2+2)) with a in Gap by lia.
 destruct (shift_roomO true n Fb Q u x Bs (repeat Tp (S (N.to_nat a-2))) (lin3m2_ahalf.WOv f' *> [S0]^^0 *> 0inf) R _
    Young Room Carry Ge eq_refl Gap) as (last & Move & A0).
 exists last. rewrite over_frozen by exact Low. rewrite left_true,free_true in *.
 exact (conj Low (conj Band (conj U (conj Move A0)))).
Qed.
Theorem exit_fail_V2 n Fb Q d ds row t c p b v :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p -> scales5 f v ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 (child_size (d::ds)) p))%Z ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr -> capT (d::ds) (row::t) rr ->
 irrFar n Fb true (S (S p)) b (fzV (S v) 0inf) Q (zoneT (d::ds) (row::t) []) c ->
 exists a dst, (2<=a)%N /\ bandV (v+f) a /\ c -[tm]->+ dst /\
 farBlank n Fb false (2+v+f) (S Q) (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr f E Size K Band Young Room H Cap (F & R & Far & Free).
 destruct (exit_fail_plan n Fb R Q d ds row t c p b v E Size K Band Far H Free)
   as (mid & u & x & Path & Carry & Fall).
 destruct (return_hit2 n Fb Q _ _ _ u x p b v mid Young Room Size K Band Cap Carry Fall)
   as (a & R' & dst & Low & Bd & Keep & Move & A).
 exists a,dst.
 refine (conj Low (conj Bd (conj (progress_trans _ _ _ _ Path Move) _))).
 intro g. apply (irr_blank n Fb false (2+v+f) 0 g). refine (conj fin_blank _).
 exists R'. exact (conj Keep A).
Qed.
Lemma band_grid z (a:N) : bandV z a ->
 exists t, z<=t<=z+2 /\ (p4 t<=Z.of_N a<=11*p4 t)%Z.
Proof.
 intros (Lo & Hi). pose proof (four_pos z) as P.
 assert (E1:p4 (z+1)=(4*p4 z)%Z) by (replace (z+1) with (S z) by lia;apply fourS).
 assert (E2:p4 (z+2)=(16*p4 z)%Z) by (replace (z+2) with (S (S z)) by lia;rewrite !fourS;ring).
 destruct (Z_le_gt_dec (Z.of_N a) (4*p4 z)) as [A|A].
 - exists z. split;[lia|]. lia.
 - destruct (Z_le_gt_dec (Z.of_N a) (16*p4 z)) as [B|B].
   + exists (z+1). split;[lia|]. rewrite E1. lia.
   + exists (z+2). split;[lia|]. rewrite E2. lia.
Qed.

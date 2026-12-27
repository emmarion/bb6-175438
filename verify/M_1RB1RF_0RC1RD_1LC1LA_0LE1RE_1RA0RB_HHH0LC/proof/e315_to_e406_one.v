(* 35 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret d31_to_e16_pi e105_to_e107_skel e105_to_e608_balance e111_to_e612_bound e12_to_e17_bval
 e17_to_f74_low e184_to_e227_upper e206_to_e742_upper e227_to_e335_child e227_to_e610_mature e229_to_e302_slope e229_to_e549_four e231_to_x06_open
 e232_to_e493_land e235_to_e538_residue e239_to_e506_start e23_to_e56_k5 e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e267_to_e581_range
 e272_to_e317_one e274_to_e318_result e27_to_e28_merge e27_to_e38_up e290_to_e549_weight e304_to_e309_five e305_to_e311_small e305_to_e312_root
 e305_to_e568_ratio e307_to_xi2_seed e308_clock_to_five e309_factors_to_numbers e30_to_e40_chk e313_entry_to_entry e313_to_e593_input
 e315_to_e316_place e318_to_e675_turn e321_quad_to_quad e331_pack_to_pack e33_to_e115_p10 e343_to_e695_law e36_to_e78_old e38_to_e579_speed
 e395_to_e761_measure e39_to_e365_tight e39_to_e523_paid e39_to_w08_pow e51_to_e111_item e72_to_e76_stop e74_to_e196_spill e76_to_e121_irr
 e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e89_to_e701_range e91_to_e358_tail e94_to_e109_gh m1_to_m2_reent.
From L3 Require lin3e322_scale.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e315_depth.
Import lin3r_rules lin3e41_fin lin3e259_block lin3e221_loop lin3e255_depth lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile
 lin3e137_cnt lin3e257_measured lin3e284_shelf lin3e284_period lin3e287_test lin3e287_level lin3e288_table lin3e307_dates lin3e312_root lin3e312_block
 lin3e289_level lin3e312_dates lin3e313_column lin3e313_travel lin3e314_clock lin3e314_here lin3e314_depth lin3e315_witness lin3e315_join.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition LimitBlock depth :=
 forall n irr l Rt v x u y a j w A b m k top c t,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in let D:=table_at ka v x u y a j w in
 let P:=block_prices ka A b m Q in
 5<=ka -> 2<=A -> t<=turns depth -> t<cycle_length m -> uniform (S m) D ->
 DatedInv n N l Rt ds A z Q top c ->
 ((forall i,i<=t -> P i) /\ 2*pairsAt A (Q+t)=2*pairsAt A Q+8*t /\
  exists dst, trip t c dst /\
    DatedInv n N l Rt ds A z (Q+t) (output ka v x u y a j w A b m (S k) Q top t) dst)
 \/
 exists q,q<t /\ (forall i,i<=q -> P i) /\ ~P (S q) /\
 2*pairsAt A (Q+q)=2*pairsAt A Q+8*q /\
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 let r:=currentR ka A (Q+q) in let ss:=rows_at ds z (Q+q) r out in
 let h:=reject_height (S m) D z (Q+q) r in
 h<=S m /\ exists mid, trip q c mid /\ DatedInv n N l Rt ds A z (Q+q) out mid /\
 located (target h D z (Q+q) r) h ds ss Rt mid /\
 exists row dst, trip h mid row /\ at_target (target h D z (Q+q) r) ds ss h Rt row /\
 row -[tm]->* dst /\ at_limit (target h D z (Q+q) r) h ds ss Rt dst.
Local Opaque located at_limit target currentR DatedInv block_prices reject_height.
Theorem limit_block depth : lin3e314_depth.DepthInv depth -> LimitBlock depth.
Proof.
 intros [_ [_ Law]] n irr l Rt v x u y a j w A b m k top c t ka N d f p ds z Q D P K B L W G T.
 destruct (Law n irr l Rt v x u y a j w A b m k top c t K B L W G T)
   as [Full|[q [Bound [Early [Fail [Count [H [mid [Path [End Z0]]]]]]]]]].
 - left. exact Full.
 - right. exists q. refine (conj Bound (conj Early (conj Fail (conj Count _)))).
   intros out r ss h. split;[exact H|]. exists mid.
   refine (conj Path (conj End (conj Z0 _))).
   pose proof (shelf_ok n irr Q A b a j w v x u y m (entry_count b m k)
     (dated_budget _ _ _ _ _ _ _ _ _ _ T)) as Ok.
   assert (S0:D 0::row_tail (S m) D=ds).
   { unfold D,table_at. rewrite profile_tail. reflexivity. }
   pose proof (dated_witness (S m) D n N l Rt A z (Q+q) out mid h) as E.
   cbv zeta in E. rewrite S0 in E.
   exact (reach_limit _ _ _ _ _ _ (E (ex_intro _ v eq_refl) Ok End H) Z0).
Qed.
Definition DepthInv d := lin3e314_depth.DepthInv d /\ LimitBlock d.
Theorem depth_successor d : 3<=d -> DepthInv d -> DepthInv (S d).
Proof.
 intros L [H _]. pose proof (lin3e314_depth.depth_successor _ L H) as N.
 exact (conj N (limit_block _ N)).
Qed.
Theorem all_depths d : 3<=d -> DepthInv d.
Proof.
 intro K. induction K.
 - pose proof (lin3e314_depth.all_depths 3 (le_n 3)) as T. exact (conj T (limit_block 3 T)).
 - exact (depth_successor _ K IHK).
Qed.
End lin3e315_depth.

Module lin3e317_depth.
Import lin3e41_fin lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e257_measured lin3e314_clock lin3e288_table lin3e283_request
 lin3e137_cnt lin3e317_dated lin3e312_root lin3e307_dates lin3e289_level lin3e284_shelf lin3e268_profile lin3e287_level lin3e313_travel lin3e317_miss
 lin3e284_period lin3e255_depth lin3e315_depth.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ReturnBlock depth :=
 forall n irr l Rt v x u y a j w A b m k top c t,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in let D:=table_at ka v x u y a j w in
 let P:=block_prices ka A b m Q in
 5<=ka -> 2<=A -> t<=turns depth -> t<cycle_length m -> uniform (S m) D ->
 DatedInv n N l Rt ds A z Q top c ->
 ((forall i,i<=t -> P i) /\ 2*pairsAt A (Q+t)=2*pairsAt A Q+8*t /\
  exists dst, trip t c dst /\
    DatedInv n N l Rt ds A z (Q+t) (output ka v x u y a j w A b m (S k) Q top t) dst)
 \/
 exists q,q<t /\ (forall i,i<=q -> P i) /\ ~P (S q) /\
 2*pairsAt A (Q+q)=2*pairsAt A Q+8*q /\
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 let r:=currentR ka A (Q+q) in let ss:=rows_at ds z (Q+q) r out in
 let h:=reject_height (S m) D z (Q+q) r in
 h<=S m /\ exists mid, trip q c mid /\ DatedInv n N l Rt ds A z (Q+q) out mid /\
 (forall g cut, h=S g -> guard_at h D z (Q+q) r cut ->
   returned n N l Rt (S m) D A z (Q+q) out mid g cut).
Local Opaque returned guard_at currentR output DatedInv reject_height.
Theorem return_block depth : LimitBlock depth -> ReturnBlock depth.
Proof.
 intros Law n irr l Rt v x u y a j w A b m k top c t ka N d f p ds z Q D P K B L W G T.
 destruct (Law n irr l Rt v x u y a j w A b m k top c t K B L W G T)
   as [Full|[q [Bound [Early [Fail [Count [H [mid [Path [End Z0]]]]]]]]]].
 - left. exact Full.
 - right. exists q. refine (conj Bound (conj Early (conj Fail (conj Count _)))).
   intros out r ss h. split;[exact H|]. exists mid.
   refine (conj Path (conj End _)).
   intros g cut Eq Guard. change (h<=S m) in H. rewrite Eq in Guard,H.
   exact (return_at_miss n irr l Rt v x u y a j w A b m k top c q mid g cut
      K B ltac:(clear -W Bound;lia) G (Early q (le_n _)) Fail T End Eq H Guard).
Qed.
Definition DepthInv d := lin3e315_depth.DepthInv d /\ ReturnBlock d.
Theorem depth_successor d : 3<=d -> DepthInv d -> DepthInv (S d).
Proof.
 intros K [H _]. pose proof (lin3e315_depth.depth_successor d K H) as Next.
 exact (conj Next (return_block _ (proj2 Next))).
Qed.
Theorem all_depths d : 3<=d -> DepthInv d.
Proof.
 intro K. induction K.
 - pose proof (lin3e315_depth.all_depths 3 (le_n 3)) as H.
   exact (conj H (return_block _ (proj2 H))).
 - exact (depth_successor _ K IHK).
Qed.
End lin3e317_depth.

Module lin3e317_nine.
Import lin3r_rules lin3e41_fin lin3e38_up lin3e316_wide lin3e316_place lin3e221_loop lin3e259_block lin3e283_live lin3e316_turn lin3e257_measured
 lin3e314_clock lin3e317_one lin3e283_request lin3e137_cnt lin3e317_dated lin3e307_dates lin3e289_level lin3e284_shelf lin3e268_profile lin3e287_level
 lin3e313_five lin3e315_run lin3e317_depth lin3e288_profile lin3e288_higher lin3e314_row lin3e314_nine lin3e312_cut.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque DatedInv cntA currentR lin3e313_peel.next_cash reject_height output place_guard.
Theorem nine_return l Rt top c :
 let z:=delayed 8 1 1 2 in
 let ds:=shelf (lowD 5 3) (d3K 5 12 13 3) (higher 5 14 15 0) 1 in
 let out:=output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 51 in
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 144 top c ->
 place_guard (d3K 5 12 13 3) middle_cash 14 ->
 exists mid, c -[tm]->+ mid /\
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 195 out mid /\
 returned 1 (cntA 2 true) l Rt 2 (standard 5 3 3 0) 8 z 195 out mid 0 14.
Proof.
 intros z ds out T Guard.
 destruct (proj2 (lin3e317_depth.all_depths 9 ltac:(clear;lia))
    1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 63
    (le_n 5) ltac:(clear;lia) ltac:(change (63<=64);clear;lia)
    ltac:(change (63<64);clear;lia) (fun i I0=>three_rows_five i (le_S _ _ I0)) T)
   as [[All _]|[q [_ [Good [Bad [_ Rest]]]]]].
 - exfalso. exact (proj1 (proj2 first_miss) (All 52 ltac:(clear;lia))).
 - pose proof (unique_cut q (Good q (le_n _)) Bad) as E. subst q.
   destruct Rest as (_ & mid & [[J _]|P] & End & Y);[discriminate|].
   pose proof (proj1 (selected_middle l Rt top c T)) as H.
   change (reject_height 2 (table_at (level 1) 3 12 13 3 14 15 0) (delayed 8 1 1 2)
     (cycle_at 1 1 2+51) (currentR (level 1) 8 (cycle_at 1 1 2+51))=1) in H.
   rewrite H in Y.
   exists mid. refine (conj P (conj End (Y 0 14 eq_refl _))).
   split;[exact (wide_middle 5 12 13 3 ltac:(clear;lia))|].
   split;[change (14<=24);clear;lia|exact Guard].
Qed.
Lemma leftover st : length (rsOf st)=24 -> length (rsOf (remaining st 14))=10.
Proof.
 destruct st as [[[xs G] a] b]. change (length xs=24 -> length (skipn 14 xs)=10).
 rewrite skipn_length. intros ->. reflexivity.
Qed.
Theorem nine_reset l Rt top c :
 let z:=delayed 8 1 1 2 in let d:=lowD 5 3 in let f:=d3K 5 12 13 3 in
 let ds:=shelf d f (higher 5 14 15 0) 1 in
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 144 top c ->
 place_guard f middle_cash 14 ->
 exists st es ts dst, length (rsOf (remaining st 14))=10 /\ c -[tm]->+ dst /\
 DatedInv 1 (cntA 2 true) l (changed f middle_cash st 14 es ts Rt)
    [d] 8 z 196 (carry_top d z 195 (currentR 5 8 195)) dst.
Proof.
 intros z d f ds T G.
 destruct (nine_return l Rt top c T G) as (mid & P & _ & es & low & st & ts & dst & _ & _ & _ & M & Run & End).
 exists st,es,ts,dst. exact (conj (leftover st M) (conj (progress_trans _ _ _ _ P Run) End)).
Qed.
End lin3e317_nine.

Module lin3e318_depth.
Import lin3e41_fin lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e257_measured lin3e314_clock lin3e287_test lin3e288_table
 lin3e283_request lin3e137_cnt lin3e312_block lin3e312_dates lin3e312_root lin3e307_dates lin3e289_level lin3e284_shelf lin3e268_profile
 lin3e287_level lin3e313_travel lin3e317_miss lin3e284_period lin3e255_depth lin3e315_depth lin3e317_depth lin3e318_result.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ChoiceBlock depth :=
 forall n irr l Rt v x u y a j w A b m k top c t,
 let ka:=level n in let N:=cntA (S n) irr in
 let d:=lowD ka v in let f:=d3K ka x u y in let p:=higher ka a j w in
 let ds:=shelf d f p m in let z:=delayed A b m (S k) in
 let Q:=cycle_at b m (S k) in let D:=table_at ka v x u y a j w in
 let P:=block_prices ka A b m Q in
 5<=ka -> 2<=A -> t<=turns depth -> t<cycle_length m -> uniform (S m) D ->
 DatedInv n N l Rt ds A z Q top c ->
 ((forall i,i<=t -> P i) /\ 2*pairsAt A (Q+t)=2*pairsAt A Q+8*t /\
  exists dst, trip t c dst /\
    DatedInv n N l Rt ds A z (Q+t) (output ka v x u y a j w A b m (S k) Q top t) dst)
 \/
 exists q,q<t /\ (forall i,i<=q -> P i) /\ ~P (S q) /\
 2*pairsAt A (Q+q)=2*pairsAt A Q+8*q /\
 let out:=output ka v x u y a j w A b m (S k) Q top q in
 let r:=currentR ka A (Q+q) in let ss:=rows_at ds z (Q+q) r out in
 let h:=reject_height (S m) D z (Q+q) r in
 h<=S m /\ exists mid, trip q c mid /\ DatedInv n N l Rt ds A z (Q+q) out mid /\
 resolution n N l Rt (S m) D A z (Q+q) out mid h.
Local Opaque resolution currentR DatedInv output reject_height lin3e314_here.located.
Theorem choice_block depth : LimitBlock depth -> ChoiceBlock depth.
Proof.
 intros Law n irr l Rt v x u y a j w A b m k top c t ka N d f p ds z Q D P K B L W G T.
 destruct (Law n irr l Rt v x u y a j w A b m k top c t K B L W G T)
   as [Full|[q [Bound [Early [Fail [Count [H [mid [Path [End Z0]]]]]]]]]].
 - left. exact Full.
 - right. exists q. refine (conj Bound (conj Early (conj Fail (conj Count _)))).
   intros out r ss h. split;[exact H|]. exists mid.
   refine (conj Path (conj End _)).
   pose proof (shelf_ok n irr Q A b a j w v x u y m (entry_count b m k)
     (dated_budget _ _ _ _ _ _ _ _ _ _ T)) as Ok.
   assert (S0:D 0::row_tail (S m) D=ds).
   { unfold D,table_at. rewrite profile_tail. reflexivity. }
   pose proof (resolve n N l Rt (S m) D v A z (Q+q) out mid h) as R.
   cbv zeta in R. rewrite S0 in R.
   refine (R eq_refl Ok End H (proj1 Z0) _).
   intros g cut Eq Guard. change (h<=S m) in H. rewrite Eq in Guard,H.
   exact (return_at_miss n irr l Rt v x u y a j w A b m k top c q mid g cut
      K B ltac:(clear -W Bound;lia) G (Early q (le_n _)) Fail T End Eq H Guard).
Qed.
Definition DepthInv d := lin3e317_depth.DepthInv d /\ ChoiceBlock d.
Theorem depth_successor d : 3<=d -> DepthInv d -> DepthInv (S d).
Proof.
 intros K [H _]. pose proof (lin3e317_depth.depth_successor d K H) as Next.
 exact (conj Next (choice_block _ (proj2 (proj1 Next)))).
Qed.
Theorem all_depths d : 3<=d -> DepthInv d.
Proof.
 intro K. induction K.
 - pose proof (lin3e317_depth.all_depths 3 (le_n 3)) as H.
   exact (conj H (choice_block _ (proj2 (proj1 H)))).
 - exact (depth_successor _ K IHK).
Qed.
End lin3e318_depth.

Module lin3e319_cut.
Import lin3e41_tow lin3e41_fin lin3e257_gate lin3e316_wide lin3e227_upper lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e257_measured
 lin3e314_clock lin3e283_request lin3e137_cnt lin3e317_dated lin3e307_dates lin3e289_level lin3e284_shelf lin3e268_profile lin3e287_level
 lin3e313_travel lin3e313_five lin3e315_nine lin3e288_profile lin3e288_higher lin3e314_row lin3e314_nine lin3e312_cut String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e318_depth lin3e318_select lin3e318_three lin3e318_probe lin3e318_path.
Definition row5 := d3K 5 12 13 3.
Definition stack5 := shelf (lowD 5 3) row5 (higher 5 14 15 0) 1.
Definition stamp5 := delayed 8 1 1 2.
Definition cut5 := choice row5 middle_cash 24.
Definition out5 top := output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 51.
Local Opaque DatedInv cntA currentR lin3e313_peel.next_cash reject_height output choice decision at_choice returned.
Theorem from_entry l Rt top c :
 DatedInv 1 (cntA 2 true) l Rt stack5 8 stamp5 144 top c ->
 let ss:=rows_at stack5 stamp5 195 (currentR 5 8 195) (out5 top) in
 decision row5 middle_cash 24 /\
 exists mid row dst, c -[L3]->+ mid /\
 DatedInv 1 (cntA 2 true) l Rt stack5 8 stamp5 195 (out5 top) mid /\
 mid -[L3]->+ row /\ at_target rejected_row stack5 ss 1 Rt row /\
 row -[L3]->* dst /\ at_choice row5 middle_cash 24 1 stack5 ss Rt dst /\
 ((tollL (dP row5)<=outR row5 middle_cash cut5)%Z ->
   returned 1 (cntA 2 true) l Rt 2 (standard 5 3 3 0) 8 stamp5 195 (out5 top) mid 0 cut5).
Proof.
 intros T ss.
 destruct (proj2 (lin3e318_depth.all_depths 9 ltac:(clear;lia))
    1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 63
    (le_n 5) ltac:(clear;lia) ltac:(change (63<=64);clear;lia)
    ltac:(change (63<64);clear;lia) (fun i I0=>three_rows_five i (le_S _ _ I0)) T)
   as [[All _]|[q [_ [Good [Bad [_ Rest]]]]]].
 - exfalso. exact (proj1 (proj2 first_miss) (All 52 ltac:(clear;lia))).
 - pose proof (unique_cut q (Good q (le_n _)) Bad) as E. subst q.
   destruct Rest as (_ & mid & [[J _]|P] & End & Y);[discriminate|].
   pose proof (proj1 (selected_middle l Rt top c T)) as H.
   change (reject_height 2 (table_at (level 1) 3 12 13 3 14 15 0) (delayed 8 1 1 2)
     (cycle_at 1 1 2+51) (currentR (level 1) 8 (cycle_at 1 1 2+51))=1) in H.
   rewrite H in Y.
   destruct (Y (wide_middle 5 12 13 3 ltac:(clear;lia)) (middle_rapid 5 12 13 3 ltac:(clear;lia)))
     as (Dec & (row & dst & Q & At & Path & Cut) & Paid).
   split;[exact Dec|]. exists mid,row,dst.
   exact (conj P (conj End (conj (trip_one mid row Q) (conj At
          (conj Path (conj Cut (Paid 0 eq_refl))))))).
Qed.
End lin3e319_cut.

Module lin3e322_limits.
Import lin3e27_geo lin3e38_sz lin3e227_upper lin3e9_unit.
Local Open Scope Z_scope.
Lemma p4_large n : (10<=n)%nat -> 100000*Z.of_nat n<=4^Z.of_nat n.
Proof.
 intro H. induction H as [|n H IH].
 - vm_compute. discriminate.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Definition gates_ok l k x M A T :=
 249*l*x<=1000*vL l k M /\
 1000*vL l k M<900*l*x /\
 4000*l*x<=1000*vL l k A /\
 1000*vL l k T<=15000*l*x.
Lemma gate_bounds l k x M A T :
 10000<=l -> 0<x -> 0<=k -> 2*k<=l*x ->
 2495*x<=10000*M -> 4*M<=x -> 7*x<=A -> T<=11*x ->
 gates_ok l k x M A T.
Proof.
 intros. unfold gates_ok,vL. repeat split;nia.
Qed.
Lemma gates_regular P l k :
 RegSz P -> 10000<=l -> 0<=k -> 2*k<=l*4^Z.of_nat P ->
 gates_ok l k (4^Z.of_nat P) ((4^Z.of_nat P-(12*Z.of_nat P+16))/4) (AP P) (tollL P).
Proof.
 intros R L K H. pose proof (proj1 R) as G.
 pose proof (p4_large P ltac:(lia)). pose proof (L_A P R).
 unfold tollL. rewrite (AP_R P R),(UK_R P R). apply gate_bounds;lia.
Qed.
End lin3e322_limits.

Module lin3e336_class.
Import lin3e322_limits lin3e227_upper lin3e9_unit lin3e38_sz lin3e123_tg lin3e105_skel.
Local Open Scope bool_scope. Local Open Scope Z_scope.
Lemma range_class z x a : x>0 -> z mod 4=3 -> x=2^a -> x<=z<2*x ->
 inGZ (Z.to_N z) (3%nat,2^a,2^(a+1)).
Proof.
 intros P M Eq B. assert (A:0<=a) by (destruct (Z_lt_ge_dec a 0); [rewrite Z.pow_neg_r in Eq by lia|];lia).
 unfold inGZ,rN. rewrite Z.pow_add_r by lia. change (2^1) with 2. split;lia.
Qed.
Lemma sized4 P a : 0<=a ->
 2^a * 4^Z.of_nat P = 2^(2*Z.of_nat P+a).
Proof. intro H. rewrite Z.pow_add_r,Z.pow_mul_r by lia. rewrite Z.mul_comm. reflexivity. Qed.
Lemma row_mark P y : RegSz P -> Z.of_nat P mod 4=0 ->
 y mod 4=3 -> 0<=y<=5*4^Z.of_nat P ->
 inGZ (Z.to_N (KR P+4-3*y))
   (3%nat,2^(2*Z.of_nat P+4),2^(2*Z.of_nat P+5)).
Proof.
 intros R B M H. rewrite (KR_R P R).
 pose proof (proj1 R). pose proof (L_A P R). pose proof (p4_large P ltac:(lia)).
 replace (2*Z.of_nat P+5) with (2*Z.of_nat P+4+1) by lia.
 eapply range_class with (x:=16*4^Z.of_nat P); [(clear - B H0 H1 H2;lia)|(clear - B M;lia)|exact (sized4 P 4 ltac:(clear;lia))|(clear - B H H0 H1 H2 M;lia)].
Qed.
Lemma row_end P y : RegSz P -> Z.of_nat P mod 4=0 ->
 y mod 4=3 -> 4*4^Z.of_nat P<=y-tollL P<8*4^Z.of_nat P ->
 inGZ (Z.to_N (y-tollL P)) (3%nat,2^(2*Z.of_nat P+2),2^(2*Z.of_nat P+3)).
Proof.
 intros R B M H. unfold tollL in *. rewrite (UK_R P R) in *.
 replace (2*Z.of_nat P+3) with (2*Z.of_nat P+2+1) by lia.
 eapply range_class with (x:=4*4^Z.of_nat P); [(clear;lia)|(clear - B M;lia)|exact (sized4 P 2 ltac:(clear;lia))|(clear - H;lia)].
Qed.
End lin3e336_class.

Module lin3e340_bounds.
Import lin3e340_fee.
Local Open Scope Z_scope.
Lemma debt_limits a p b c x :
 1000000<=a -> 0<=100*p<=a ->
 0<=b<=x -> 0<=c -> 4*x<=a -> 4*c<=a ->
 0<=debt a p b c x<=33*(a*a).
Proof. unfold debt. intros. nia. Qed.
Lemma net_limits a p l e b c x t :
 1000000<=a -> 0<=100*p<=a -> 3*l=4*a-1 -> 200*(a*a)<=e<=1024*(a*a) ->
 0<=b<=x -> 0<=c -> 4*x<=a -> 4*c<=a ->
 15*(t-6)=net a p l e b c x ->
 let f:=1024*(a*a) in f*f<=t-2<2*(f*f).
Proof.
 intros A P L E B C X Y T f.
 pose proof (debt_limits a p b c x A P B C X Y) as H.
 unfold net in T. fold f in T. set (h:=debt a p b c x) in *.
 assert (Z0: 100000<=f /\ 1024*a<=f /\ 30*h<=f /\ 10000*(2*p+6)<=f)
   by (clear - A H P;unfold f;nia).
 assert (W:0<=x + (8*l+11*p+42) - 3 + (128*a*x+e-h)<=2*f) by (clear - A H P E L X B;unfold f;nia).
 assert (U:0<=30*f*h<=f*f) by (clear - Z0 H;nia).
 assert (V:0<=120*(2*p+6)*(f+1)<=f*f) by (clear - Z0 P;nia).
 assert (J:100000*f<=f*f) by (clear - Z0;nia).
 rewrite Z.pow_2_r in T. lia.
Qed.
End lin3e340_bounds.

Module lin3e340_class.
Import lin3e237_value lin3e238_poly lin3e239_charge lin3e38_sz lin3e38_lvk lin3e42_fast lin3e229_hit lin3e257_div lin3e16_child lin3e336_class
 lin3e123_tg lin3e340_fee lin3e340_bounds lin3e20_zone.
Local Open Scope Z_scope.
Definition mark P g :=
 inGZ g (3%nat,2^(2*Z.of_nat P+4),2^(2*Z.of_nat P+5)).
Lemma child_power P :
 FF (pc3 P)*FF (pc3 P)=2^(2*Z.of_nat (Pnx P)+4).
Proof.
 unfold FF,pc3,Pnx. rewrite <- Z.pow_add_r by lia.
 change 4 with (2^2) at 1. rewrite <- Z.pow_mul_r by lia. f_equal. lia.
Qed.
Lemma child_mark P b c x g :
 RegA P -> Z.of_nat P mod 4=0 -> b mod 4=3 -> x mod 4=3 ->
 0<=b<=x -> 0<=c -> 4*x<=4^Z.of_nat P -> 4*c<=4^Z.of_nat P ->
 Z.of_N g=hitCost P b c ->
 mark (Pnx P) (Z.to_N (token P x g)-2)%N.
Proof.
 intros R P4 B4 X4 B C X Y G.
 pose proof (proj1 R) as U. pose proof (proj1 U) as N0.
 pose proof (fee_form P b c x g U G) as V.
 pose proof (fee_mod _ _ _ _ _ _ _ _ P4 (charge_mod P R) B4 X4 V) as M.
 pose proof (net_limits _ _ _ _ _ _ _ _ (lin3e38_sz.A_big P U)
    (conj (Z.mul_nonneg_nonneg 100 (Z.of_nat P) ltac:(clear;lia) (Nat2Z.is_nonneg P)) (lin3e38_lvk.p4_lin P ltac:(clear - N0;lia))) (L_A P U) (charge_limits P U)
    B C X Y V) as T.
 cbv zeta in T. rewrite <- third_ff in T.
 assert (D:FF (pc3 P)*FF (pc3 P)>0) by
   (apply Z.lt_gt;apply Z.mul_pos_pos;unfold FF;apply Z.pow_pos_nonneg;(clear;lia)).
 replace (Z.to_N (token P x g)-2)%N with (Z.to_N (token P x g-2)) by (clear - D M T;lia).
 unfold mark. replace (2*Z.of_nat (Pnx P)+5) with (2*Z.of_nat (Pnx P)+4+1) by (clear;lia).
 exact (range_class _ _ _ D M (child_power P) T).
Qed.
End lin3e340_class.

Module lin3e323_relay.
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e39_link lin3e9_unit lin3e11_inv lin3e27_inv lin3e20_zone lin3e257_gate lin3e316_cross lin3e227_upper
 lin3e223_cycle lin3e228_free lin3e223_place lin3e227_relay lin3e221_loop lin3e259_block lin3e257_measured lin3e36_resK lin3e323_land lin3e323_place
 lin3e323_base.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma keep_front d r xs j :
 0<j -> valid_writes d xs -> Firstd d r xs ->
 valid_writes d (firstn j xs) /\ Firstd d r (firstn j xs).
Proof.
 intros P A [X [Y Z0]]. split;[exact (TrGL_firstn _ _ _ _ _ _ xs j A)|].
 split;[exact X|]. split;[exact Y|]. destruct j;[lia|destruct xs;exact Z0].
Qed.
Definition budget n N A Q :=
 let ka:=level n in
 2*pairsAt A (Q+1)<=N /\ fitsK ka (basePair ka (pairsAt A Q)+10) /\
 gates ka (indexAt A (Q+2)) (waitingAt A (Q+2)).
Definition front_cost ka v A Q j :=
 let d:=lowD ka v in let r:=currentR ka A Q in
 fits_before d r j (AP (dP d)) /\ (tollL (dP d)<=outR d r j)%Z.
Local Opaque balanceAt paid_zone valid_writes fresh_prefix outR fits_before.
End lin3e323_relay.

Module lin3e324_norm.
Import lin3e309_factors lin3e38_sz lin3e134_tok lin3e224_class lin3e224_guard lin3e223_place lin3e308_narrow lin3e308_clock lin3e309_orbit
 lin3e321_poly lin3e321_rate lin3e35_kap lin3e321_quad.
Local Open Scope Z_scope.
Lemma meter196 : close (1000*2^270*meter 5 8 196) (1593*base_power 5).
Proof. unfold close. split;[|split];apply Z.leb_le;vm_compute;reflexivity. Qed.
Definition rk := 1000*2^270.
Definition rd := 16*65536.
Definition rc := magC*163200*1593.
Definition rs := 1000*rd*rk.
Definition sizeR ka := 4^Z.of_nat (upperP ka).
Local Opaque rk magC lin3e27_geo.lam2.
Theorem root_product x w b y m t :
 w=16*b^4 -> x=65536*w^4 ->
 close m (magC*w^3) -> close t (163200*b^3) -> close (rk*y) (1593*b) ->
 995*rc*x<=rs*(m*(t*y))<=1005*rc*x.
Proof.
 intros W X M T Y.
 pose proof (quad _ _ _ _ _ _ 1 1 M T Y ltac:(unfold close;lia)) as Q.
 assert (E:rc*x=rd*((magC*w^3*(163200*b^3))*(1593*b*1))).
 { unfold rc,rd. rewrite X,W. ring. }
 replace (995*rc*x) with (995*(rc*x)) by ring.
 replace (1005*rc*x) with (1005*(rc*x)) by ring.
 rewrite E.
 set (p:=(magC*w^3*(163200*b^3))*(1593*b*1)) in *.
 replace (995*(rd*p)) with (rd*(995*p)) by ring.
 replace (1005*(rd*p)) with (rd*(1005*p)) by ring.
 replace (rs*(m*(t*y))) with (rd*(1000*((m*t)*(rk*y*1)))) by (unfold rs;ring).
 assert (U:0<=rd) by (unfold rd;lia).
 exact (conj (Z.mul_le_mono_nonneg_l _ _ _ U (proj1 Q)) (Z.mul_le_mono_nonneg_l _ _ _ U (proj2 Q))).
Qed.
Local Opaque meter tok mag.
Lemma root_band ka A Q :
 (3<=ka)%nat -> lin3e224_class.largeExp ka (lin3e259_block.indexAt A Q) (lin3e259_block.waitingAt A Q) ->
 close (rk*meter ka A Q) (1593*base_power ka) ->
 995*rc*sizeR ka<=rs*root_value ka A Q<=1005*rc*sizeR ka.
Proof.
 intros K E Y.
 assert (B:1024<=base_power ka) by exact (proj1 (lin3e134_tok.A_big ka K)).
 assert (W:1024<=4^Z.of_nat (PK ka)) by (pose proof (lin3e38_sz.A_big _ (regP ka K));lia).
 rewrite (value_factor _ _ _ K E),mag_form,<- (Z.mul_assoc 17 _ _),
   (Z.mul_comm (meter _ _ _)),(Z.mul_assoc 17 _ _),token_form by exact K.
 exact (root_product _ _ _ _ _ _ (base_four ka) (raised_power ka) (mag_near _ W) (tok_near _ B) Y).
Qed.
Lemma root196 : 995*rc*sizeR 5<=rs*root_value 5 8 196<=1005*rc*sizeR 5.
Proof. exact (root_band 5 8 196 ltac:(lia) (five_exp 196) meter196). Qed.
End lin3e324_norm.

Module lin3e321_compare.
Import lin3e27_geo lin3e39_inst.
Local Open Scope Z_scope.
Lemma compare_up a b c d f g x y z :
 0<c -> 0<d -> 0<=x -> 0<=f -> 0<=g ->
 c*y<=a*x -> d*z=f*y -> g*f*a<=c*d*b ->
 g*z<=b*x.
Proof.
 intros C D X F G H E J.
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (c*d) (Z.mul_pos_pos _ _ C D))).
 replace (c*d*(g*z)) with (g*(c*(d*z))) by ring. rewrite E.
 replace (g*(c*(f*y))) with (g*f*(c*y)) by ring.
 eapply Z.le_trans;[exact (Z.mul_le_mono_nonneg_l _ _ _ (Z.mul_nonneg_nonneg _ _ G F) H)|].
 rewrite !Z.mul_assoc. exact (Z.mul_le_mono_nonneg_r _ _ _ X J).
Qed.
Lemma compare_down a b c d f g x y z :
 0<c -> 0<d -> 0<=x -> 0<=f -> 0<=g ->
 a*x<=c*y -> d*z=f*y -> c*d*b<=g*f*a ->
 b*x<=g*z.
Proof.
 intros C D X F G H E J.
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (c*d) (Z.mul_pos_pos _ _ C D))).
 replace (c*d*(g*z)) with (g*(c*(d*z))) by ring. rewrite E.
 replace (g*(c*(f*y))) with (g*f*(c*y)) by ring.
 eapply Z.le_trans;[|exact (Z.mul_le_mono_nonneg_l _ _ _ (Z.mul_nonneg_nonneg _ _ G F) H)].
 rewrite !Z.mul_assoc. exact (Z.mul_le_mono_nonneg_r _ _ _ X J).
Qed.
Definition num j := 1000*muL (lamT 1)^Z.of_nat j.
Definition deno j b := b*lamT 1^Z.of_nat j*lamT 1.
End lin3e321_compare.

Module lin3e324_price.
Import lin3e27_geo lin3e309_factors lin3e38_k2 lin3e38_lvl lin3e223_place lin3e308_clock lin3e309_orbit lin3e321_compare lin3e322_limits
 lin3e311_bounds lin3e305_room lin3e318_ratio lin3e324_norm lin3e322_scale lin3e309_five lin3e259_block lin3e227_upper lin3e9_unit lin3e257_measured
 lin3e323_relay.
Local Open Scope Z_scope.
Definition costR j := 1000*muL lam2^Z.of_nat j.
Definition capR j b := b*lam2^Z.of_nat j*lam2.
Lemma ratioR i : 1*root_value 5 8 (196+i)=lam2^Z.of_nat i*root_value 5 8 196.
Proof. rewrite Z.mul_1_l. exact (value_orbit 5 8 196 i ltac:(lia) ltac:(lia) (five_exp 196)). Qed.
Lemma halfR l k r S : 2<=l -> 0<=r -> 2^2066*vL l k r<=S ->
 0<=vL l k r -> 2*k<=S.
Proof. intros L R B U. assert (A:2*vL l k r<=S) by lia. unfold vL in A. clear - A L R;nia. Qed.
Local Opaque currentR kap2K vL.
Lemma shift_half ka : 2*kap2K ka<=row_scale ka 0 -> 2*kap2K ka<=lam2*sizeR ka.
Proof. exact (fun H=>H). Qed.
Lemma half5 : 2*kap2K 5<=lam2*sizeR 5.
Proof.
 apply (shift_half 5). exact (halfR lam2 (kap2K 5) (currentR 5 8 144) (row_scale 5 0)
  ltac:(unfold lam2;lia) (five_nonnegative 144) (proj1 (proj2 start_limits)) (proj1 start_limits)).
Qed.
Definition signs i j :=
 costR (Nat.pred j)*lam2^Z.of_nat i*(1005*rc)<=rs*1*capR (Nat.pred j) 4000 /\
 rs*1*capR j 15000<=costR j*lam2^Z.of_nat i*(995*rc).
Local Opaque AP tollL.
Lemma price_test ka v A Q j :
 (3<=ka)%nat -> 2*kap2K ka<=lam2*sizeR ka ->
 costR (Nat.pred j)*root_value ka A Q<=capR (Nat.pred j) 4000*sizeR ka ->
 capR j 15000*sizeR ka<=costR j*root_value ka A Q ->
 front_cost ka v A Q j.
Proof.
 intros K M H J. unfold root_value,costR,capR,sizeR in H,J.
 assert (L:10000<=lam2) by (clear;unfold lam2;lia).
 assert (B:2<=lam2) by (clear;unfold lam2;lia).
 destruct (gates_regular (upperP ka) lam2 (kap2K ka) (regPL ka 1 K) L
    (kap_all ka 0 K) M) as (_ & _ & W & T).
 split.
 - exact (cap_up lam2 (kap2K ka) (currentR ka A Q) (AP (upperP ka)) (Z.of_nat (Nat.pred j)) 4000 (4^Z.of_nat (upperP ka)) B W H).
 - exact (over_bound (lowD ka v) (currentR ka A Q) j _ B
    (cap_down lam2 (kap2K ka) (currentR ka A Q) (tollL (upperP ka)) (Z.of_nat j) 15000 (4^Z.of_nat (upperP ka)) B T J)).
Qed.
Theorem front_price i j : signs i j -> front_cost 5 3 8 (196+i) j.
Proof.
 intros [U D].
 assert (S:0<rs) by (apply Z.ltb_lt;vm_compute;reflexivity).
 assert (X:0<=sizeR 5) by (unfold sizeR;apply Z.pow_nonneg;clear;lia).
 assert (L:10000<=lam2) by (clear;unfold lam2;lia).
 assert (B:2<=lam2) by (clear;unfold lam2;lia).
 assert (F:0<=lam2^Z.of_nat i) by (clear;apply Z.pow_nonneg;unfold lam2;lia).
 assert (G:forall j,0<=costR j) by (clear;intro;unfold costR;apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;unfold muL,lam2;lia]).
 pose proof (compare_up _ _ _ _ _ _ _ _ _ S Z.lt_0_1 X F (G (Nat.pred j)) (proj2 root196) (ratioR i) U) as H.
 pose proof (compare_down _ _ _ _ _ _ _ _ _ S Z.lt_0_1 X F (G j) (proj1 root196) (ratioR i) D) as J.
 exact (price_test 5 3 8 (196+i) j ltac:(clear;lia) half5 H J).
Qed.
End lin3e324_price.

Module lin3e324_cost.
Import lin3e27_geo lin3e324_norm lin3e323_relay lin3e324_price.
Local Open Scope Z_scope. Local Open Scope bool_scope.
Definition lineR i := (101-18*i)%nat.
Definition testR i :=
 let j:=lineR i in
 Z.leb (costR (Nat.pred j)*lam2^Z.of_nat i*(1005*rc)) (rs*1*capR (Nat.pred j) 4000) &&
 Z.leb (rs*1*capR j 15000) (costR j*lam2^Z.of_nat i*(995*rc)).
Lemma prices : List.forallb testR (List.seq 0 6)=true.
Proof. vm_compute. reflexivity. Qed.
Theorem six_prices i : (i<6)%nat -> front_cost 5 3 8 (196+i) (lineR i).
Proof.
 intro L. pose proof (proj1 (List.forallb_forall _ _) prices i
   (proj2 (List.in_seq 6 0 i) ltac:(lia))) as E.
 unfold testR in E. apply Bool.andb_true_iff in E.
 exact (front_price i (lineR i) (conj (proj1 (Z.leb_le _ _) (proj1 E)) (proj1 (Z.leb_le _ _) (proj2 E)))).
Qed.
End lin3e324_cost.

Module lin3e336_bounds.
Import lin3e27_geo lin3e322_limits lin3e324_norm lin3e227_upper lin3e324_price lin3e324_cost lin3e38_sz.
Local Open Scope Z_scope.
Lemma price_bounds l k x t :
 10000<=l -> 0<x -> 0<=k -> 2*k<=l*x -> 10*x<=t -> 3*t<=32*x ->
 4000*l*x<=1000*vL l k (5*x) /\
 1000*vL l k (t+4*x)<=15200*l*x /\
 16000*l*x<=1000*vL l k (17*x) /\ 17*x<t+8*x.
Proof. intros. unfold vL. repeat split; nia. Qed.
Lemma price_room P l k : RegSz P -> 10000<=l -> 0<=k ->
 let x:=4^Z.of_nat P in let t:=tollL P in
 2*k<=l*x ->
 4000*l*x<=1000*vL l k (5*x) /\
 1000*vL l k (t+4*x)<=15200*l*x /\
 16000*l*x<=1000*vL l k (17*x) /\ 17*x<t+8*x.
Proof.
 intros R L K x t H. apply price_bounds; try assumption.
 all: pose proof (proj1 R); pose proof (p4_large P ltac:(lia)); pose proof (L_A P R);
   unfold x,t,tollL;rewrite ?(UK_R P R);lia.
Qed.
Local Open Scope bool_scope.
Definition tight i :=
 let j:=lineR i in
 Z.leb (costR (Nat.pred j)*lam2^Z.of_nat i*(1005*rc)) (rs*1*capR (Nat.pred j) 4000) &&
 Z.leb (rs*1*capR j 15200) (costR j*lam2^Z.of_nat i*(995*rc)) &&
 Z.leb (costR j*lam2^Z.of_nat i*(1005*rc)) (rs*1*capR j 16000).
Lemma six_tight : forallb tight (seq 0 6)=true.
Proof. vm_compute. reflexivity. Qed.
End lin3e336_bounds.

Module lin3e336_prices.
Import lin3e27_geo lin3e309_factors lin3e38_k2 lin3e223_place lin3e321_compare lin3e305_room lin3e318_ratio lin3e324_norm lin3e322_scale
 lin3e259_block lin3e227_upper lin3e257_measured lin3e257_gate lin3e316_cross lin3e324_price lin3e324_cost lin3e336_bounds lin3e38_lvl.
Local Open Scope bool_scope. Local Open Scope Z_scope.
Definition row_bounds ka v A q j :=
 let d:=lowD ka v in let r:=currentR ka A q in let x:=sizeR ka in
 fits_before d r j (5*x) /\
 4*x<=outR d r j-tollL (upperP ka)<8*x.
Local Opaque currentR lin3e9_unit.AP tollL outR fits_before kap2K.
Lemma row_test ka v A q j :
 (3<=ka)%nat -> 2*kap2K ka<=lam2*sizeR ka ->
 costR (Nat.pred j)*root_value ka A q<=capR (Nat.pred j) 4000*sizeR ka ->
 capR j 15200*sizeR ka<=costR j*root_value ka A q ->
 costR j*root_value ka A q<=capR j 16000*sizeR ka ->
 row_bounds ka v A q j.
Proof.
 intros K M H J U. unfold root_value,costR,capR in H,J,U.
 assert (L:10000<=lam2) by (clear;unfold lam2;lia).
 assert (B:2<=lam2) by lia.
 destruct (price_room (upperP ka) lam2 (kap2K ka) (regPL ka 1 K) L
    (kap_all ka 0 K) M) as (W & T & V & Z0).
 split.
 - exact (cap_up _ _ _ _ _ _ _ B W H).
 - pose proof (over_bound (lowD ka v) (currentR ka A q) j _ B
    (cap_down _ _ _ _ _ _ _ B T J)) as Lo.
   pose proof (under (lowD ka v) (currentR ka A q) j _ B
    (cap_up _ _ _ _ _ _ _ B V U)) as Hi.
   fold (sizeR ka) in Lo,Hi,Z0. lia.
Qed.
Theorem row_prices i : (i<6)%nat -> row_bounds 5 3 8 (196+i) (lineR i).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) six_tight i
   (proj2 (in_seq 6 0 i) ltac:(lia))) as E.
 unfold tight in E. repeat rewrite Bool.andb_true_iff in E.
 destruct E as [[U D] V]. apply Z.leb_le in U,D,V.
 assert (S:0<rs) by (apply Z.ltb_lt;vm_compute;reflexivity).
 assert (X:0<=sizeR 5) by (unfold sizeR; apply Z.pow_nonneg;clear;lia).
 assert (F:0<=lam2^Z.of_nat i) by (clear;apply Z.pow_nonneg;unfold lam2;lia).
 assert (G:forall j,0<=costR j) by (clear;intro;unfold costR;apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;unfold muL,lam2;lia]).
 apply row_test; [clear;lia|exact half5| | |].
 - exact (compare_up _ _ _ _ _ _ _ _ _ S Z.lt_0_1 X F (G _) (proj2 root196) (ratioR i) U).
 - exact (compare_down _ _ _ _ _ _ _ _ _ S Z.lt_0_1 X F (G _) (proj1 root196) (ratioR i) D).
 - exact (compare_up _ _ _ _ _ _ _ _ _ S Z.lt_0_1 X F (G _) (proj2 root196) (ratioR i) V).
Qed.
End lin3e336_prices.

Module lin3e336_train.
Import lin3e41_tow lin3e9_unit lin3e11_inv lin3e15_cross lin3e27_inv lin3e257_gate lin3e316_cross lin3e257_measured lin3e18_geo lin3e323_land
 lin3e323_place lin3e324_norm lin3e9_inv lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cap_fresh d r xs M : 2<=dlam d -> valid_writes d (fresh_prefix d r xs) ->
 length (fresh_prefix d r xs)=length xs -> fits_before d r (length xs) M ->
 Forall (fun z=>z<=M) (fresh_prefix d r xs).
Proof.
 intros L (_ & _ & G & V) Len Fit. unfold fits_before in Fit.
 rewrite <- Len in Fit. unfold fresh_prefix in *.
 destruct (trR_hd (KR (dP d)) (map gz (gapsOf (dP d) xs)) r) as [tl Eq].
 rewrite Eq in *. destruct tl as [|h tl]; [constructor|].
 cbn [removelast] in *.
 match goal with |- Forall _ (r::?ys) => set (rest:=ys) in * end.
 change (muL (dlam d)^Z.of_nat (length rest)*vL (dlam d) (dkap d) r <=
    dlam d^Z.of_nat (length rest)*vL (dlam d) (dkap d) M) in Fit.
 pose proof (geoL_range (dlam d) L (dkap d) r rest r M G (Forall_inv V) (Z.le_refl r) Fit) as A.
 apply Forall_forall. rewrite Forall_forall in A. intros z Hz. exact (proj2 (proj1 (A z Hz))).
Qed.
Lemma row_train ka v xs r :
 let d:=lowD ka v in let P:=dP d in
 (3<=ka)%nat -> valid_writes d xs -> Firstd d r xs ->
 fits_before d r (length xs) (AP P) ->
 fits_before d r (length xs) (5*sizeR ka) ->
 let ys:=fresh_prefix d r xs in
 length ys=length xs /\
 Forall (fun y=> y mod mZ (dh d)=dc d /\ dlo d<=y<=5*sizeR ka) ys /\
 outR d r (length xs) mod mZ (dh d)=dc d.
Proof.
 intros d P K U F Fit H ys.
 destruct (bottom_ledger ka v K) as (D & C & A & Land & Gap).
 destruct (e27_trail_next P (dh d) (dc d) (dlam d) (dkap d) (dlo d)
   (AP P) (proj1 (proj2 D)) (CrossG [dcl d] P) (fun _=>I)
   (wide_step d D Land) Gap xs r U (proj1 F) (proj2 (proj2 F)) (proj1 (proj2 F)) Fit)
   as (_ & Valid & Len & _ & Exit & _).
 pose proof (cap_fresh d r xs _ (proj1 (proj2 D)) Valid Len H) as T.
 split; [exact Len|]. split.
 - destruct Valid as (Res & Bounds & _). rewrite Forall_forall in Res,Bounds,T |- *.
   intros z Hz. exact (conj (Res z Hz) (conj (proj1 (Bounds z Hz)) (T z Hz))).
 - rewrite <- (fresh_exit d xs r D U F Gap). exact Exit.
Qed.
End lin3e336_train.

Module lin3e336_rows.
Import lin3e38_k2 lin3e324_norm lin3e259_block lin3e227_upper lin3e9_unit lin3e257_measured lin3e257_gate lin3e316_cross lin3e324_cost lin3e41_tow
 lin3e38_sz lin3e336_prices lin3e336_train lin3e11_inv lin3e9_inv lin3e123_tg lin3e323_land lin3e336_class lin3e38_lvl lin3e223_place.
Local Open Scope bool_scope. Local Open Scope Z_scope.
Definition marks_ok P gs :=
 Forall (fun y=>inGZ y (3%nat,2^(2*Z.of_nat P+4),2^(2*Z.of_nat P+5))) gs.
Definition end_ok P g :=
 inGZ g (3%nat,2^(2*Z.of_nat P+2),2^(2*Z.of_nat P+3)).
Definition row_gaps d r xs := gapsOf (dP d) (fresh_prefix d r xs).
Definition row_pay d r (xs:list Z) := Z.to_N (outR d r (length xs)-tollL (dP d)).
Definition residues d :=
 Z.of_nat (dP d) mod 4=0 /\ 0<=dlo d /\
 (forall y,y mod mZ (dh d)=dc d -> y mod 4=3).
Lemma res5 : residues (lowD 5 3).
Proof.
 split; [change (Z.of_nat (upperP 5) mod 4=0);vm_compute;reflexivity|]. split; [apply N2Z.is_nonneg|].
 change (forall y,y mod mZ 10=c2K 5 -> y mod 4=3).
 assert (E:mZ 10=4194304) by (vm_compute;reflexivity).
 assert (F:c2K 5=3787427) by (vm_compute;reflexivity).
 rewrite E,F. intros y H. lia.
Qed.
Lemma row_scale_ok ka v xs r :
 let d:=lowD ka v in let P:=dP d in let x:=sizeR ka in
 (3<=ka)%nat -> residues d -> valid_writes d xs -> Firstd d r xs ->
 fits_before d r (length xs) (AP P) -> fits_before d r (length xs) (5*x) ->
 4*x<=outR d r (length xs)-tollL P<8*x ->
 length (row_gaps d r xs)=length xs /\ marks_ok P (row_gaps d r xs) /\ end_ok P (row_pay d r xs).
Proof.
 intros d P x K (B & Lo & M) V F Fit H J.
 destruct (row_train ka v xs r K V F Fit H) as (L & A & W).
 assert (R:RegSz P) by exact (regPL ka 1 K).
 unfold row_gaps,gapsOf. split;[rewrite length_map;exact L|]. split.
 - unfold marks_ok. apply Forall_forall. intros y Y. apply in_map_iff in Y.
   destruct Y as [z [<- Z1]]. rewrite Forall_forall in A.
   destruct (A z Z1) as [Z2 [Z3 Z4]].
   exact (row_mark P z R B (M z Z2) (conj (Z.le_trans _ _ _ Lo Z3) Z4)).
 - exact (row_end P _ R B (M _ W) J).
Qed.
Theorem six_rows i xs :
 let d:=lowD 5 3 in let r:=currentR 5 8 (196+i) in let P:=upperP 5 in
 (i<6)%nat -> length xs=lineR i -> valid_writes d xs -> Firstd d r xs ->
 length (row_gaps d r xs)=length xs /\ marks_ok P (row_gaps d r xs) /\ end_ok P (row_pay d r xs).
Proof.
 intros d r P I L V F. destruct (row_prices i I) as [H J].
 destruct (six_prices i I) as [Fit _]. rewrite <-L in Fit,H,J.
 exact (row_scale_ok 5 3 xs r ltac:(clear;lia) res5 V F Fit H J).
Qed.
End lin3e336_rows.

Module lin3e339_middle.
Import lin3e321_band lin3e257_gate lin3e316_cross lin3e41_tow lin3e38_sz lin3e38_lvl lin3e9_inv lin3e11_inv lin3e38_up lin3e227_upper lin3e319_cut
 lin3e336_class lin3e336_rows lin3e316_blocks lin3e316_place lin3e316_wide lin3e336_train lin3e40_l3 lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope bool_scope. Local Open Scope Z_scope.
Definition next_marks d r j := gapsOf (dP d) (map (outR d r) (seq 0 j)).
Definition next_pay d r j := Z.to_N (outR d r j-tollL (dP d)).
Lemma partial_scale d r st j :
 let P:=dP d in let x:=4^Z.of_nat P in
 RegSz P -> residues d -> LvD d -> wide d -> InvLd d st -> Firstd d r (rsOf st) ->
 (j<=length (rsOf st))%nat -> place_guard d r j ->
 fits_before d r j (5*x) -> 4*x<=outR d r j-tollL P<8*x ->
 marks_ok P (next_marks d r j) /\ end_ok P (next_pay d r j).
Proof.
 intros P x R (B & Lo & M) D W A F J Guard H U.
 destruct (wide_prefix d st r j D W A F J (proj1 Guard)) as (_ & V & Len & E).
 assert (T:length (firstn j (rsOf st))=j) by (rewrite firstn_length;lia).
 assert (C:Forall (fun z=>z<=5*x) (written d r st j)).
 { exact (cap_fresh d r (firstn j (rsOf st)) _ (proj1 (proj2 D)) V
    (eq_trans Len (eq_sym T)) ltac:(rewrite T;exact H)). }
 split.
 - unfold next_marks,marks_ok,gapsOf. rewrite <- (writes_exact _ _ _ _ D A F J).
   destruct V as (Res & Range & _). rewrite Forall_forall in Res,Range,C |- *.
   intros g Y. apply in_map_iff in Y. destruct Y as [z [<- Z1]].
   exact (row_mark P z R B (M z (Res z Z1)) (conj (Z.le_trans _ _ _ Lo (proj1 (Range z Z1))) (C z Z1))).
 - exact (row_end P _ R B (M _ E) U).
Qed.
Lemma res_middle : residues row5.
Proof.
 split;[change (Z.of_nat (PL 5 2) mod 4=0);vm_compute;reflexivity|].
 split;[apply N2Z.is_nonneg|].
 change (forall y,y mod mZ 12=c3h 5 -> y mod 4=3).
 assert (E:mZ 12=67108864) by (vm_compute;reflexivity).
 assert (F:c3h 5=64170367) by (vm_compute;reflexivity).
 rewrite E,F. intros y H. lia.
Qed.
Lemma middle_scale ka a b c r st j :
 let d:=d3K ka a b c in let P:=PL ka 2 in let x:=unit_size ka in
 (3<=ka)%nat -> residues d -> LvD d -> InvLd d st -> Firstd d r (rsOf st) ->
 (j<=length (rsOf st))%nat -> place_guard d r j ->
 fits_before d r j (5*x) -> 4*x<=outR d r j-tollL (dP d)<8*x ->
 marks_ok P (next_marks d r j) /\ end_ok P (next_pay d r j).
Proof.
 intros d P x K B D. exact (partial_scale d r st j (regPL ka 2 K) B D (wide_middle ka a b c K)).
Qed.
Local Opaque outR lin3e313_five.middle_cash InvLd Firstd next_pay next_marks.
End lin3e339_middle.

Module lin3e340_linked.
Import lin3e41_tow lin3e34_tr lin3e20_zone lin3e257_gate lin3e257_exit lin3e257_budget lin3e261_pay lin3e257_div String lin3e340_class lin3e290_train
 lin3e290_route lin3e271_full lin3e288_class lin3e336_rows lin3e42_fast.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque outR train_cost token mark.
Lemma paid_mark d e rs G g gf u r :
 let s:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 RegA P -> residues d -> LvD d -> InvLd d s -> betweenD d e s u ->
 Firstd d r rs -> roomR d r (List.length rs) ->
 mark (Pnx P) (Z.to_N (payment d r (brief s))-2)%N.
Proof.
 intros s P R [B [_ M]] D A J F C.
 destruct (linked_train d e rs G g gf u r D J F C) as (b & c & [U [B0 B1]] & [_ [C0 C1]] & L & Eq).
 destruct (last_valid d rs r D (proj1 A) F C) as [X [_ X1]].
 pose proof (max_width d D) as W.
 assert (O:last (newL P r rs) 0=outR d r (List.length rs)) by exact (scalar_exit d s r D A F).
 change (mark (Pnx P) (Z.to_N (token P (outR d r (List.length rs)) g)-2)%N).
 rewrite Eq, <- O.
 exact (child_mark P b c (last (newL P r rs) 0) _ R B (M b U) (M _ X)
    (conj B0 L) C0 ltac:(clear - W X1;unfold P;lia) ltac:(clear - W C1;unfold P;lia)
    (train_price d b c D B0 C0)).
Qed.
End lin3e340_linked.

Module lin3e340_dated.
Import lin3e41_tow lin3e38_up lin3e20_zone lin3e257_gate lin3e261_pay lin3e257_counts lin3e258_forecast lin3e259_shape lin3e221_loop lin3e259_block
 lin3e283_scheme lin3e283_live lin3e263_age lin3e259_index lin3e257_measured lin3e258_scale lin3e259_linked lin3e259_origin lin3e263_rule lin3e283_age
 lin3e313_peel lin3e38_k2 String lin3e319_cut lin3e340_class lin3e336_rows lin3e42_fast lin3e340_linked lin3e38_lvl.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition carry_gap d z Q r :=
 (Z.to_N (payment d r (recover d (clockAt Q) (countAt (source z) Q) r))-2)%N.
Local Opaque mark payment recover outR.
Local Transparent currentR.
Lemma dated_mark d f ds st hi t z Q r top :
 let rows:=d::f::ds in
 RegA (dP d) -> residues d ->
 TowD rows -> fixedClass d -> TInv rows (st::hi::t) ->
 Firstd d r (rsOf st) -> scheduled rows (st::hi::t) z Q top ->
 fullAt Q=true -> due_here d z Q r ->
 mark (Pnx (dP d)) (carry_gap d z Q r).
Proof.
 intros rows Y B L K T R [V _] Full Due.
 pose proof (proj1 (proj2 L)) as Ch.
 destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
 pose proof (linked_summary d f st u r (proj1 L) K (proj1 Init) R) as E.
 destruct (proj2 V) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
 cbv zeta in E. rewrite C,M in E. unfold carry_gap. rewrite (proj1 E).
 unfold fullAt in Full. apply Nat.eqb_eq in Full. rewrite Full in C.
 pose proof (proj2 (scalar_room d st r (proj1 L) (proj1 T) R)
   ltac:(rewrite M;exact Due)) as Z0.
 destruct st as [[[rs G] [g|]] [gf|]];try discriminate.
 exact (paid_mark d f rs G g gf u r Y B (proj1 L) (proj1 T) (proj1 Init) R Z0).
Qed.
Lemma tower_mark n N l Rt v A z Q top c f ds :
 let ka:=level n in let d:=lowD ka v in
 let rows:=d::f::ds in let r:=currentR ka A Q in
 residues d -> TowD rows -> DatedInv n N l Rt rows A z Q top c ->
 fullAt Q=true -> due_here d z Q r ->
 mark (PL ka 2) (carry_gap d z Q r).
Proof.
 intros ka d rows r B L [S0 [V [F _]]] Full Due.
 pose proof (schedule_length _ _ _ _ _ S0) as Len.
 fold ka r in S0,V,F,Len. destruct (rows_at rows z Q r top) as [|st [|hi t]];try discriminate Len.
 assert (K:(3<=ka)%nat) by (clear;unfold ka,level;lia).
 assert (R:RegA (dP d)) by exact (regA_PL ka 1 K).
 assert (H:fixedClass d) by exact (hres2_K ka K).
 pose proof (dated_mark d f ds st hi t z Q r top R B L H) as U.
 specialize (U V).
 specialize (U (proj2 F)).
 exact (U S0 Full Due).
Qed.
Definition paid195 := carry_gap (lowD 5 3) stamp5 195 (currentR 5 8 195).
Local Opaque DatedInv InvLd Firstd.
End lin3e340_dated.

Module lin3e329_single.
Import lin3e96_ind lin3e137_cnt lin3e268_sizes lin3e36_res lin3e91_irr lin3e53_q3d lin3e72_ind lin3e17_val.
Local Open Scope nat_scope.
Lemma regular_offset m : Nat.even m=true ->
 nnL m=cntA m true-i0K (S m+2).
Proof. intro E. unfold nnL,cntA,kL. rewrite E. lia. Qed.
Lemma shift_count n : Z.of_nat n=1957%Z -> n-4=1953.
Proof. lia. Qed.
Local Opaque cntA.
Lemma last_index : nnL 2=1953.
Proof. rewrite (regular_offset 2 eq_refl). exact (shift_count (cntA 2 true) chunks_five). Qed.
Definition actualFb := Z.to_N (Fb1I 3 (seqL 2) lin3e53_q3d.q3_Fb (dtsN 3924)).
Local Opaque lin3e91_irr.Fb1I.
End lin3e329_single.

Module lin3e332_shape.
Import lin3e37_lean lin3e330_generate lin3e108_l1s lin3e327_plan lin3e332_fast lin3e331_read lin3e332_schedule lin3e332_append lin3e330_five.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma head5 : five_plan=(431,None)::tl five_plan.
Proof. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma five_lead : lead 5 1953 3 g5 = [send 5 1955 3;send 5 1955 4;L6K 5].
Proof.
 unfold g5. rewrite lead_eq,reset_G by (rewrite head5;discriminate).
 reflexivity.
Qed.
Definition first_gap := start_gap 5 h5 f5.
Local Lemma trlO_none ka i n Gx objs m tl0 : trlO ka i n Gx objs ((m,None)::tl0)=trlO ka (i+2) (m+1) (L6K ka) (OFull (lin3e94_trunc.objT ka i n m Gx)::objs) tl0.
Proof. reflexivity. Qed.
Lemma tail_shape G :
 trlO 5 1739 433 G [] five_plan =
 schedule 5 1741 432 (L6K 5) [] (tl five_plan) ++
 [OFull (Z.to_N ((14-quick 5 1741 434)/3),[send 5 1739 434;G])].
Proof.
 rewrite schedule_ok. rewrite head5 at 1.
 rewrite trlO_none. rewrite <- (postpend 5 (tl five_plan) 1741 432 (L6K 5) []).
 rewrite <- long_ok. reflexivity.
Qed.
End lin3e332_shape.

Module lin3e332_result.
Import lin3b2_rle lin3e35_kap lin3e36_res lin3e92_inv lin3e330_generate lin3e111_item lin3e123_tg lin3e123_chk lin3e9_inv lin3e109_gh lin3e331_unit
 lin3e108_l1s lin3e327_plan lin3e123_data lin3e331_read lin3e331_pack lin3e332_append lin3e330_five lin3e329_single lin3e332_test lin3e332_shape
 lin3e96_ind.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition known5 := first_classes ++ [M 1 31396 31397].
Definition remainder5 w R := trailR [first_gap] (den (start_runs 5 h5 f5 w R) 0inf).
Local Opaque first_classes five_plan lin3e332_fast.quick lin3e332_schedule.send pack kobsb trlO runsL rrOf start_runs.
Lemma rendered5 :
 exists ks,
 pack 5 (lead 5 1953 3 g5) (trlO 5 1739 433 first_gap [] five_plan)
 = Some (ks,[pending5;first_gap]) /\
 kobsb ks first_classes=true /\ gapb pending5 1 31396 31397=true.
Proof.
 pose proof table_ok as H. unfold test5,packed5 in H.
 destruct (pack 5 lead5 walk5) as [[ks gs]|] eqn:E; [|discriminate].
 exists (ks++[packA gs (PK 5) finalA]). split.
 - rewrite five_lead,tail_shape. fold lead5 walk5 finalA pending5.
   exact (pack_last 5 walk5 lead5 ks gs finalA [pending5;first_gap] E).
 - now apply andb_true_iff in H.
Qed.
Lemma attach_marker its a b r :
 itemsV (its++[XM a]) (trailR [b] r) = itemsV its (trailR [a;b] r).
Proof. rewrite itemsV_app. reflexivity. Qed.
Lemma marker_class a : gapb a 1 31396 31397=true ->
 Forall2 inItB [XM a] (map toIt [M 1 31396 31397]).
Proof. intro G. constructor; [exact (gapb_ok _ _ _ _ G)|constructor]. Qed.
Local Opaque start_gap itemsV trailR.
Lemma objects5 w R :
 exists its, rrOf 5 (nnL 2) 3 g5 [] (runs5 w R) = itemsV its (remainder5 w R) /\
 Forall2 inItB its (map toIt known5).
Proof.
 destruct rendered5 as (ks & P & K & G).
 destruct (read_generated 5 1953 3 g5 _ (start_runs 5 h5 f5 w R) _ _ _
   ltac:(lia) ltac:(unfold expOK;change (i0K 5) with 4;lia) P K) as [D F].
 exists (letters ks++[XM pending5]). split.
 - rewrite last_index. unfold remainder5. rewrite attach_marker. unfold runs5,generated. fold first_gap. exact D.
 - unfold known5. rewrite map_app. apply Forall2_app; [exact F|].
   exact (marker_class pending5 G).
Qed.
End lin3e332_result.

Module lin3e346_margin.
Import lin3e237_value lin3e238_poly lin3e239_charge lin3e38_sz lin3e38_lvk lin3e42_fast lin3e229_hit lin3e257_div lin3e16_child lin3e340_fee
 lin3e340_bounds.
Local Open Scope Z_scope.
Lemma net_margin a p l e b c x t :
 1000000<=a -> 0<=100*p<=a -> 3*l=4*a-1 -> 200*(a*a)<=e<=1024*(a*a) ->
 0<=b<=x -> 0<=c -> 4*x<=a -> 4*c<=a ->
 15*(t-6)=net a p l e b c x ->
 let f:=1024*(a*a) in f*f+4*f<=t-2<2*(f*f)-4*f.
Proof.
 intros A P L E B C X Y T f.
 pose proof (debt_limits a p b c x A P B C X Y) as H.
 unfold net in T. fold f in T. set (h:=debt a p b c x) in *.
 assert (Z0: 100000<=f /\ 1024*a<=f /\ 30*h<=f /\ 10000*(2*p+6)<=f)
   by (clear - A H P;unfold f;nia).
 assert (W:0<=x + (8*l+11*p+42) - 3 + (128*a*x+e-h)<=2*f) by (clear - A H P E L X B;unfold f;nia).
 assert (U:0<=30*f*h<=f*f) by (clear - Z0 H;nia).
 assert (V:0<=120*(2*p+6)*(f+1)<=f*f) by (clear - Z0 P;nia).
 assert (J:100000*f<=f*f) by (clear - Z0;nia).
 rewrite Z.pow_2_r in T. lia.
Qed.
Definition margin P G :=
 let f:=FF (pc3 P) in
 Z.of_N G mod 4=3 /\ f*f+4*f<=Z.of_N G<2*(f*f)-4*f.
Lemma child_margin P b c x g :
 RegA P -> Z.of_nat P mod 4=0 -> b mod 4=3 -> x mod 4=3 ->
 0<=b<=x -> 0<=c -> 4*x<=4^Z.of_nat P -> 4*c<=4^Z.of_nat P ->
 Z.of_N g=hitCost P b c ->
 margin P (Z.to_N (token P x g)-2)%N.
Proof.
 intros R P4 B4 X4 B C X Y G.
 pose proof (proj1 R) as U. pose proof (proj1 U) as N0.
 pose proof (fee_form P b c x g U G) as V.
 pose proof (fee_mod _ _ _ _ _ _ _ _ P4 (charge_mod P R) B4 X4 V) as M.
 pose proof (net_margin _ _ _ _ _ _ _ _ (lin3e38_sz.A_big P U)
    (conj (Z.mul_nonneg_nonneg 100 (Z.of_nat P) ltac:(clear;lia) (Nat2Z.is_nonneg P)) (lin3e38_lvk.p4_lin P ltac:(clear - N0;lia))) (L_A P U) (charge_limits P U)
    B C X Y V) as T.
 cbv zeta in T. rewrite <- third_ff in T.
 assert (D:0<FF (pc3 P)) by (unfold FF;apply Z.pow_pos_nonneg;(clear;lia)).
 assert (E:Z.of_N (Z.to_N (token P x g)-2)=token P x g-2) by (clear - T D;nia).
 unfold margin. rewrite E. exact (conj M T).
Qed.
End lin3e346_margin.

Module lin3e320_product.
Import lin3e41_tow lin3e38_up lin3e39_cyc lin3e27_geo lin3e39_inst lin3e257_budget lin3e257_forget lin3e257_counts lin3e258_forecast lin3e259_shape
 lin3e283_scheme lin3e263_age lin3e259_index lin3e258_scale lin3e259_linked lin3e283_age lin3e313_peel lin3e302_rise lin3e302_pure lin3e290_advance
 String.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque factor kapLv vL muL lamNext.
Theorem weight_product d e s r u :
 LvD d -> ChD d e -> InvLd d s -> Firstd d r (rsOf s) ->
 betweenD d e s u -> phaseR (brief s)=0%nat ->
 let n:=List.length (rsOf s) in let l:=dlam d in
 (lamNext l*l^Z.of_nat n)*vL (dlam e) (dkap e) u=
 factor (dP d) l*muL l^Z.of_nat (n-1)*vL l (dkap d) r.
Proof.
 destruct s as [[[rs G] [g|]] [gf|]];try solve [intros _ _ _ _ _ H;discriminate].
 intros D [_ [L [C _]]] H F B _.
 destruct (zero_link d e rs G u B) as [Ne T].
 pose proof (link_weight d e rs G u T) as A. cbv zeta in A.
 pose proof (proj1 (proj2 D)) as Pos.
 pose proof (geometry (dlam d) (dkap d) r rs Ne (proj1 (proj2 (proj2 (proj1 H))))
   (lin3e39_cyc.first_hd _ _ _ _ _ r rs Ne F)) as Law.
 cbv zeta. rewrite L,C,<-kapLv_unf.
 change (rsOf (rs,G,None,None)) with rs.
 rewrite (Z.mul_comm (lamNext _) (_^_)). rewrite <-Z.mul_assoc,A.
   rewrite Z.mul_assoc. rewrite (Z.mul_comm (_^_) (factor _ _)),<-Z.mul_assoc,Law. ring.
Qed.
Theorem zero_product d f ds s t z Q r top :
 let n:=countAt (source z) Q in let l:=dlam d in
 TowD (d::f::ds) -> fixedClass d -> TInv (d::f::ds) (s::t) ->
 Firstd d r (rsOf s) -> scheduled (d::f::ds) (s::t) z Q top -> clockAt Q=O ->
 (lamNext l*l^Z.of_nat n)*vL (dlam f) (dkap f) (next_cash d z Q r)=
 factor (dP d) l*muL l^Z.of_nat (n-1)*vL l (dkap d) r.
Proof.
 intros n l D K T R [B X] Z0. destruct t as [|hi t];[contradiction|].
 pose proof (proj1 (proj2 D)) as Ch.
 destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
 pose proof (linked_summary d f s u r (proj1 D) K (proj1 Init) R) as E.
 destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
 cbv zeta in E. rewrite C,M in E.
 pose proof (weight_product d f s r u (proj1 D) Ch (proj1 T) R (proj1 Init)
   (eq_trans (proj1 (proj2 B)) Z0)) as A.
 cbv zeta in A. rewrite M in A. unfold next_cash. rewrite (proj2 E). exact A.
Qed.
End lin3e320_product.

Module lin3e320_input.
Import lin3e41_tow lin3e27_geo lin3e257_gate lin3e255_tick lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e263_age lin3e259_index
 lin3e257_measured lin3e259_origin lin3e283_age lin3e313_peel lin3e38_k2 lin3e313_five lin3e302_pure lin3e309_factors lin3e309_orbit lin3e308_clock
 lin3e259_move String lin3e319_cut lin3e320_product.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque factor vL lamNext lin3e227_relay.balanceAt.
Theorem dated_product n N l Rt v f tail A z Q top c :
 let d:=lowD (level n) v in let ds:=d::f::tail in
 let r:=currentR (level n) A Q in let t:=countAt (source z) Q in
 TowD ds -> DatedInv n N l Rt ds A z Q top c -> clockAt Q=O ->
 (lamNext (dlam d)*dlam d^Z.of_nat t)*vL (dlam f) (dkap f) (next_cash d z Q r)=
 factor (dP d) (dlam d)*muL (dlam d)^Z.of_nat (t-1)*vL (dlam d) (dkap d) r.
Proof.
 intros d ds r t D [X T] C. fold r in X,T.
 destruct (rows_at ds z Q r top) as [|s u];[exact (False_rect _ (proj1 (proj2 T)))|].
 exact (zero_product d f tail s u z Q r top D (hres2_K (level n) ltac:(unfold level;lia))
  (proj1 T) (proj2 (proj1 (proj2 T))) X C).
Qed.
Lemma same_input d z Q Y r s :
 clockAt Q=O -> clockAt Y=3%nat ->
 countAt (source z) Y=(countAt (source z) Q+2)%nat ->
 LvD d -> s=scaleR d (scaleR d (scaleR d r)) ->
 next_cash d z Y s=next_cash d z Q r.
Proof.
 intros A B E D ->. unfold next_cash,incoming,originLast. rewrite A,B,E.
 rewrite !prior_scale by exact D.
 replace (priorN 3 (countAt (source z) Q+2)) with (priorN 0 (countAt (source z) Q))
    by (unfold priorN;change ((3+1)/2)%nat with 2%nat;change ((0+1)/2)%nat with 0%nat;lia). reflexivity.
Qed.
Local Transparent lowD.
Lemma root_step Q :
 currentR 5 8 (Q+1)=scaleR (lowD 5 3) (currentR 5 8 Q).
Proof.
 pose proof (value_orbit 5 8 Q 1 ltac:(lia) ltac:(lia) (five_exp Q)) as H.
 unfold root_value in H. change (Z.of_nat 1) with 1 in H. rewrite Z.pow_1_r in H.
 exact (proj2 (vL_aff lam2 ltac:(clear;unfold lam2;lia) (kap2K 5) (currentR 5 8 Q) (currentR 5 8 (Q+1))) H).
Qed.
Lemma same_middle :
 middle_cash=next_cash (lowD 5 3) stamp5 192 (currentR 5 8 192).
Proof.
 refine (same_input (lowD 5 3) stamp5 192 195 _ _ eq_refl eq_refl eq_refl
    (root_ok 5 10 11 3 ltac:(lia)) _).
 rewrite <- (root_step 192),<-(root_step (192+1)),<-(root_step (192+1+1)). reflexivity.
Qed.
End lin3e320_input.

Module lin3e320_five.
Import lin3e41_tow lin3e41_fin lin3e27_geo lin3e39_inst lin3e223_place lin3e221_loop lin3e259_block lin3e283_live lin3e263_age lin3e259_index
 lin3e257_measured lin3e283_age lin3e313_peel lin3e313_five lin3e302_pure lin3e309_factors String lin3e320_input.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition mid_value := vL (lamT 1) (kapT 5 1) middle_cash.
Local Opaque factor vL lamNext currentR next_cash DatedInv lin3e137_cnt.cntA.
Lemma root_product n N l Rt v x u y tail A z Q top c :
 let ka:=level n in let d:=lowD ka v in let f:=d3K ka x u y in
 let t:=countAt (source z) Q in
 TowD (d::f::tail) -> DatedInv n N l Rt (d::f::tail) A z Q top c -> clockAt Q=O ->
 (lamNext lam2*lam2^Z.of_nat t)*vL (lamT 1) (kapT ka 1) (next_cash d z Q (currentR ka A Q))=
 factor (upperP ka) lam2*muL lam2^Z.of_nat (t-1)*root_value ka A Q.
Proof.
 intros ka d f t D T C. exact (dated_product n N l Rt v f tail A z Q top c D T C).
Qed.
Local Opaque lam2 muL lamT kapT upperP root_value.
End lin3e320_five.

Module lin3e322_guard.
Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e321_band lin3e321_compare lin3e305_room lin3e40_w4 lin3e318_ratio lin3e322_limits lin3e316_place
 lin3e257_gate lin3e322_scale lin3e41_fin.
Local Open Scope Z_scope.
Local Opaque lamT kapT muL vL unit_size lin3e9_unit.AP lin3e227_upper.tollL num deno.
Theorem marker_tests ka a b c r V :
 let d:=d3K ka a b c in
 (3<=ka)%nat -> 2*kapT ka 1<=lamT 1*unit_size ka ->
 V=vL (lamT 1) (kapT ka 1) r ->
 num 11*V<=deno 11 249*unit_size ka ->
 deno 12 900*unit_size ka<=num 12*V ->
 num 13*V<=deno 13 4000*unit_size ka ->
 deno 14 15000*unit_size ka<=num 14*V ->
 roomR d r 11 /\ ~roomR d r 12 /\ place_guard d r 14.
Proof.
 intros d K Half -> A B C T.
 assert (Large:10000<=lamT 1) by (vm_compute;discriminate).
 pose proof (lamT_ge 1) as L.
 destruct (gates_regular (PL ka 2) (lamT 1) (kapT ka 1) (regPL ka 2 K) Large
    (kap_all ka 1 K) Half) as (U & W & X & Y).
 split.
 - exact (cap_up (lamT 1) (kapT ka 1) r _ 11 249 (unit_size ka) L U A).
 - split.
   + exact (proj1 (Z.lt_nge _ _) (cap_strict (lamT 1) (kapT ka 1) r _ 12 900 (unit_size ka) L ltac:(clear;lia) W B)).
   + split.
     * right. exact (cap_up (lamT 1) (kapT ka 1) r _ 13 4000 (unit_size ka) L X C).
     * exact (over_bound d r 14 _ L (cap_down (lamT 1) (kapT ka 1) r _ 14 15000 (unit_size ka) L Y T)).
Qed.
End lin3e322_guard.

Module lin3e341_return.
Import lin3e257_measured lin3e313_peel lin3e317_one lin3e317_prefix lin3e288_profile String lin3e319_cut.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma one_cash D z Q r : cash 1 D z Q r=next_cash (D 0) z Q r.
Proof. reflexivity. Qed.
Lemma one_reset D z Q r : last_reset 0 D z Q r=carry_top (D 0) z Q r.
Proof. reflexivity. Qed.
Lemma std_low : standard 5 3 3 0 0=lowD 5 3.
Proof. reflexivity. Qed.
Lemma std_mid : standard 5 3 3 0 1=row5.
Proof. reflexivity. Qed.
Local Opaque lin3e283_scheme.rows_at lin3e137_cnt.cntA lin3e316_turn.changed lin3e316_place.place_guard lin3e283_live.DatedInv.
End lin3e341_return.

Module lin3e343_double.
Import lin3e41_tow lin3e38_up lin3e20_zone lin3e257_gate lin3e257_budget lin3e273_local lin3e257_counts lin3e257_free lin3e258_forecast
 lin3e283_scheme lin3e263_tick lin3e258_scale lin3e263_rule lin3e283_age lin3e313_peel lin3e283_test String lin3e340_class lin3e336_rows lin3e42_fast
 lin3e340_linked lin3e343_read.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque report next_cash lin3e259_origin.incoming lin3e259_origin.recover lin3e261_pay.payment mark.
Lemma double_reset d f h ds e z Q r top s st hi ts :
 let rows:=d::f::h::ds in
 RegA (dP f) -> residues f -> TowD rows -> fixedClass d ->
 TInv rows (s::st::hi::ts) -> Firstd d r (rsOf s) ->
 scheduled rows (s::st::hi::ts) z Q top ->
 fullAt Q=true -> fullAt (age z Q)=true -> canPay rows e z Q r top ->
 mark (Pnx (dP f))
   (stored (report f (over z) (age z Q+1) (next_cash d z (Q+1) (scaleR d r)))).
Proof.
 intros rows R Res D K T F [A [B _]] Full Upper Pay.
 pose proof (proj1 (proj2 D)) as C.
 pose proof (proj2 (proj2 D)) as D1.
 pose proof (proj1 (proj2 D1)) as C1.
 pose proof (proj2 (proj2 (proj2 C))) as K1.
 pose proof (proj2 (proj2 T)) as T1.
 destruct (link_exists _ _ _ _ _ _ C T) as [u I0].
 pose proof (initial_first _ _ _ _ _ C I0) as F1.
 destruct (link_exists _ _ _ _ _ _ C1 T1) as [v I1].
 pose proof (summary_at _ _ _ _ z _ _ (proj1 D) K (proj1 I0) F A) as [W _].
 pose proof (summary_at _ _ _ _ (over z) _ _ (proj1 D1) K1 (proj1 I1) F1 B) as [Y _].
 change (payable d r (report d z Q r) /\
    if fullAt Q then lost z<=Q/4 /\ canPay (f::h::ds) e (over z) (age z Q)
       (forecast d r (report d z Q r)) top else True) in Pay.
 rewrite Full,W in Pay. destruct Pay as [P [_ P1]].
 destruct (read_after _ _ _ _ _ z _ (proj1 D) K C (proj1 T) F (proj1 I0) A P Full)
   as [E [_ J]].
 rewrite J. rewrite E in P1.
 assert (P2:payable f u (brief st)) by (rewrite <-Y;exact (proj1 P1)).
 pose proof (proj1 (proj2 (read_after _ _ _ _ _ (over z) _ (proj1 D1) K1 C1
    (proj1 T1) F1 (proj1 I1) B P2 Upper))) as Eq.
 rewrite Eq.
 destruct (full_form _ _ _ B Upper) as (rs & G & g & gf & ->).
 pose proof (proj2 (scalar_room f _ u (proj1 D1) (proj1 T1) F1) (proj1 P2)) as Room.
 unfold stored.
 exact (paid_mark f h rs G g gf v u R Res (proj1 D1) (proj1 T1) (proj1 I1) F1 Room).
Qed.
End lin3e343_double.

Module lin3e343_gap.
Import lin3e41_tow lin3e20_zone lin3e257_gate lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e257_measured lin3e263_rule lin3e283_age
 lin3e313_peel lin3e283_test lin3e38_k2 lin3e313_five String lin3e319_cut lin3e340_class lin3e336_rows lin3e42_fast lin3e343_read lin3e343_double.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque mark stored report next_cash.
Lemma carry_at n N l Rt v f h ds A z Q top c e :
 let ka:=level n in let d:=lowD ka v in let r:=currentR ka A Q in
 let rows:=d::f::h::ds in
 RegA (dP f) -> residues f -> TowD rows ->
 DatedInv n N l Rt rows A z Q top c ->
 fullAt Q=true -> fullAt (age z Q)=true -> canPay rows e z Q r top ->
 mark (Pnx (dP f))
   (stored (report f (over z) (age z Q+1) (next_cash d z (Q+1) (scaleR d r)))).
Proof.
 intros ka d r rows R B L [X [T [F _]]] W U P.
 pose proof (schedule_length _ _ _ _ _ X) as Len.
 fold ka r in X,T,F,Len. destruct (rows_at rows z Q r top) as [|s [|st [|hi ts]]];try discriminate Len.
 exact (double_reset d f h ds e z Q r top s st hi ts R B L
    (hres2_K ka ltac:(clear;unfold ka,level;lia)) T (proj2 F) X W U P).
Qed.
Definition high_gap := stored (report row5 (over stamp5) 48 middle_cash).
Local Opaque DatedInv canPay currentR scaleR lin3e137_cnt.cntA.
End lin3e343_gap.

Module lin3e406_entry.
Import Individual62 lin3e91_chain lin3e197_guard lin3e395_band lin3e329_single lin3e404_entry.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma offset_mod m fb p total :
 total mod 4=3 -> gap_value m fb p total mod 4 =
 (minGap m+initial_width m fb+2-thrD m) mod 4.
Proof. intro E. rewrite gap_residue. lia. Qed.
Definition offset6 := (minGap 2+initial_width 2 actualFb+2-thrD 2) mod 4.
Local Opaque lin3e93_sweep.p4 minGap thrD.
End lin3e406_entry.

Module lin3e406_tail.
Import String lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Import lin3e329_single lin3e96_ind lin3e358_cover lin3e91_sweep lin3e404_tail.
Local Open Scope list_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e259_block.currentR lin3e257_gate.outR lin3e137_cnt.cntA lin3e259_block.indexAt lin3e259_block.waitingAt Lres nnL lin3e94_trunc.TrS.
Definition tagged_sweep :=
 exists c total, c0 -[L3]->+ swCfg 2 (SwO (N.to_nat 16411559) 1 c) /\
 swForm (SwO (N.to_nat 16411559) 1 c) /\
 (level_price-9*Z.of_N 16411559-5<=Z.of_N (aO 1 c)<=p4 (N.to_nat 16411559+9))%Z /\
 (total mod 4=3)%Z /\ Z.of_N (aO 1 c)=sweep_value 2 actualFb (N.to_nat 16411559) total.
End lin3e406_tail.

Module lin3e406_one.
Import Individual62 lin3e329_single lin3e406_entry lin3e406_eval.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma combine_offsets x y z : x mod 4=2 -> y mod 4=3 -> z mod 4=2 ->
 (x+y+2-z) mod 4=1.
Proof. lia. Qed.
Theorem offset_one : offset6=1.
Proof. exact (combine_offsets _ _ _ min_mod (start_mod actualFb) thr_mod). Qed.
End lin3e406_one.

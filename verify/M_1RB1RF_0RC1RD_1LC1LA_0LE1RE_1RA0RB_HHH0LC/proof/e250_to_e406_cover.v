(* 25 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi e101_to_e121_lev e105_to_e107_skel e106_to_e194_cut
 e111_to_e612_bound e123_to_e707_start e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e210_to_e221_start e213_to_e220_choice e221_to_e613_wide
 e224_to_e483_uniform e227_to_e335_child e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e231_to_x06_open e232_to_e493_land e234_to_h08_back
 e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e249_end_to_fall e252_to_e391_range e259_to_i38_budget e272_to_e317_one
 e274_to_e318_result e275_to_e348_fourth e27_to_e28_merge e27_to_e38_up e307_to_xi2_seed e30_to_e40_chk e313_entry_to_entry e313_to_e593_input
 e315_to_e316_place e315_to_e406_one e322_to_e345_three e343_to_e695_law e38_to_e579_speed e395_to_e761_measure e39_to_e365_tight e39_to_w08_pow
 e51_to_e111_item e51_to_e93_frz e52_to_e53_q3 e55_to_e63_step e72_to_e76_stop e74_to_e196_spill e82_to_e90_run e84_to_zq_form e87_to_e608_exact
 e91_to_e358_tail e93_to_e612_life e94_to_e109_gh e98_to_e130_ind.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e250_both.
Import lin3e241_size lin3e221_loop lin3e243_place lin3e243_affine lin3e243_range lin3e244_cap lin3e244_move lin3e244_loop lin3e244_five lin3e38_up
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma both_aligned n r h a :
 let ka:=level n in let z:=both3 ka r a in
 6<=h -> series3 ka r h -> (p4 (odd4 n)<=Z.of_nat a)%Z ->
 aligned3 ka (shift3 ka 4 r) z /\ length (rsOf z)=2.
Proof.
 intros ka z D F Y.
 set (b:=shift3 ka 1 r).
 pose proof (proj2 (initial_front n b a 0%N Y (F 1 ltac:(lia)))) as S0a.
 destruct (seed3 ka r h a ltac:(lia) F S0a) as (W & Len & Al).
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (two_shapes ka r 2 _ W) as (A & B & J & _ & V).
 destruct (next_zone ka r h 2 _ K F ltac:(lia) ltac:(rewrite Len;lia) Al A) as (T & _).
 destruct (next_zone ka r h 3 _ K F ltac:(lia) ltac:(rewrite J,Len;lia) T B) as (U & _).
 split;[exact U|rewrite Len in V;exact V].
Qed.
End lin3e250_both.

Module lin3e275_mass.
Import lin3t_round lin3b1_jump lin3e16_child lin3e20_zone lin3e236_deposit lin3e42_fast lin3e216_room lin3e38_lvl lin3e245_fire lin3e38_lvk
 lin3e239_cells lin3e239_charge lin3e190_merge lin3e38_sz lin3e39_sz lin3e229_hit lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma front_price ka x g rho m s inc :
 (3<=ka)%nat -> 4*x<=4^Z.of_nat (front3 ka) ->
 0<=hitValue (front3 ka) x (Z.of_N g) -> fired4 ka x g rho m s inc ->
 Z.of_N g+Z.of_N m<=4096*p4 (front3 ka+front3 ka).
Proof.
 intros K U H (_ & O & _). unfold hitValue in H.
 pose proof (proj1 (regA_PL ka 2 K)) as R. change (PL ka 2) with (front3 ka) in R.
 set (P:=front3 ka) in *. pose proof (proj2 (charge_limits _ R)) as A.
 pose proof (A_big _ R) as B. pose proof (L_A _ R) as L.
 pose proof (n_A _ R) as D. pose proof (OGPE_R _ R) as E.
 rewrite p4plus,p4_eq. set (a:=4^Z.of_nat P) in *.
 assert (M:1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (T:128*a*x<=32*(a*a)).
 { replace (128*a*x) with (32*a*(4*x)) by ring.
   rewrite (Z.mul_assoc 32 a a). apply Z.mul_le_mono_nonneg_l;lia. }
 replace ((128*a+1)*x) with (128*a*x+x) in O by ring. lia.
Qed.
Lemma front_mass ka x g rho m s inc G :
 let q:=fourthSize ka in
 (3<=ka)%nat -> 4*x<=4^Z.of_nat (front3 ka) ->
 0<=hitValue (front3 ka) x (Z.of_N g) -> fired4 ka x g rho m s inc ->
 Z.of_N G<=p4 q ->
 Z.of_nat (mass (FO q t1) s (N.to_nat (inc+m)) (N.to_nat G))<=8192*p4 q.
Proof.
 intros q K X H F D.
 pose proof (front_price ka x g rho m s inc K X H F) as A.
 destruct F as (_ & _ & _ & B). fold q in B.
 set (P:=front3 ka) in *. set (c:=(2*P+3)%nat) in *.
 pose proof (even_cells (S c) rho) as L.
 assert (T:(P+P<=q /\ c+2<=q /\ 5<=q)%nat) by (unfold q,fourthSize,Pnx,c,P;lia).
 pose proof (compare_p4 (P+P) q ltac:(lia)).
 pose proof (compare_p4 (c+2) q ltac:(lia)) as U. rewrite p4_eq in U at 1. fold (FF c) in U.
 pose proof (p4_lin q ltac:(lia)) as M. rewrite <-p4_eq in M.
 unfold mass. rewrite !Nat2Z.inj_add,odd_cells. lia.
Qed.
End lin3e275_mass.

Module lin3e301_visits.
Import lin3e41_tow lin3e38_up lin3e257_gate lin3e257_budget lin3e257_forget lin3e259_shape lin3e258_scale lin3e257_peak lin3e228_free.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque sizeTest outR scaleR localNext.
Lemma free_orbit d s r i :
 LvD d -> fixedClass d -> InvLd d s -> Firstd d r (rsOf s) ->
 phaseR (brief s)=0 ->
 (forall j,j<3 -> (sizeTest d (atR d j (r,brief s))<=dM d)%Z) ->
 i<=3 -> exists t a, InvLd d t /\ Firstd d a (rsOf t) /\
   atR d i (r,brief s)=(a,brief t).
Proof.
 intros D K H F B U. induction i as [|i IH];intro L.
 - exists s,r. exact (conj H (conj F eq_refl)).
 - destruct (IH ltac:(lia)) as (t & a & T & R & E).
   assert (P:phaseR (brief t)=i).
   { pose proof (phase_at d r (brief s) i) as V.
     rewrite E,B,Nat.add_0_l,Nat.mod_small in V by lia. exact V. }
   assert (W:hasSpace t).
   { destruct t as [[[rs G] [g|]] [gf|]];try exact I.
     change (3=i) in P. lia. }
   specialize (U i ltac:(lia)). rewrite E in U.
   assert (M:roomR d a (length (rsOf t))).
   { apply (proj2 (scalar_room d t a D T R)).
     rewrite <-marker_brief. exact U. }
   destruct (class_next d t a D K T R W M) as [I0 J].
   exists (slot d a t),(scaleR d a). split;[exact I0|]. split;[exact J|].
   change (moveR d (atR d i (r,brief s))=(scaleR d a,brief (slot d a t))).
   rewrite E,slot_next by assumption. reflexivity.
Qed.
End lin3e301_visits.

Module lin3e301_hit.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget lin3e259_index lin3e258_scale lin3e257_counts lin3e263_scheme lin3e257_jump
 lin3e257_peak lin3e287_limit lin3e216_room lin3e214_end lin3e288_reserve lin3e288_lifts lin3e288_class lin3e288_group lin3e292_room lin3e20_zone
 lin3e290_peak lin3e289_part lin3e297_band lin3e301_visits lin3e300_group lin3e300_plan lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma reset_group d x :
 phaseR (snd x)=3 ->
 reset_top d (fst x) (snd x)=snd (moveR d x).
Proof. destruct x as [a [[[j G] [g|]] [f|]]];try discriminate;reflexivity. Qed.
Local Opaque sizeTest moveR valid_exit collision.
Lemma loaded_collision d s r mode Q :
 LvD d -> fixedClass d -> InvLd d s -> Firstd d r (rsOf s) ->
 regular d -> lin3e288_lifts.gates d -> loaded d (brief s) ->
 dated mode Q (brief s) -> clockAt Q=0 -> fits_at d mode Q r 4 ->
 collision d (jumpR d r (brief s) 3) /\ loaded d (new_top d r (brief s)).
Proof.
 intros D K H F R G B A C M.
 pose proof (proj1 (proj2 D)) as L.
 pose proof (input_nonneg _ _ _ D H F) as N.
 pose proof (proj2 (lin3e290_peak.last_test d mode Q r (brief s) 4 D A) M) as Y.
 pose proof (earlier _ _ _ _ D N Y) as U.
 assert (Z0:phaseR (brief s)=0) by exact (eq_trans (proj1 (proj2 A)) C).
 assert (V:forall i,i<=3 -> valid_exit d (sizeTest d (atR d i (r,brief s)))).
 { intros i I0.
   destruct (free_orbit d s r i D K H F Z0 (fun j J=>U j ltac:(lia)) I0)
     as (t & a & T & J & E).
   specialize (U i ltac:(lia)). rewrite E in U |- *. exact (valid_size _ _ _ D T J U). }
 rewrite jump_exact by exact L.
 pose proof (paid_group d (r,brief s) D R G Z0 B (V 0 ltac:(lia)) (V 1 ltac:(lia))
    (V 2 ltac:(lia)) (V 3 ltac:(lia)) (peak d _ 1 3 L N ltac:(lia))) as C3.
 split;[exact C3|].
 assert (Phase:phaseR (snd (atR d 3 (r,brief s)))=3) by (rewrite phase_at,Z0;reflexivity).
 unfold new_top. rewrite reset_group by exact Phase.
 exact (reset_loaded _ _ (proj1 R) Phase (V 3 ltac:(lia)) C3).
Qed.
Lemma loaded_gap d p j G :
 separation (S (Pnx (dP d))) p -> between_sizes (dP d) p G ->
 loaded d (j,G,None,None).
Proof.
 intros [K _] [H _]. change (rich (dP d) G).
 set (P:=dP d) in *. unfold rich. rewrite <-p4plus.
 pose proof (compare_p4 (6+(P+P)) (p+S (Pnx P)) ltac:(unfold Pnx;lia)) as T.
 rewrite p4plus in T. change (p4 6) with 4096%Z in T. lia.
Qed.
End lin3e301_hit.

Module lin3e346_save.
Import lin3e9_unit lin3e238_poly lin3e38_sz lin3e42_fast lin3e123_tg lin3e20_zone lin3e340_class lin3e105_skel lin3e344_word lin3e297_threshold
 lin3e288_reserve lin3e230_cost lin3e9_inv lin3e227_upper lin3e34_tr lin3e346_margin lin3e214_end lin3e93_sweep.
Local Open Scope Z_scope.
Lemma fees_mod P b :
 RegA P -> Z.of_nat P mod 4=0 ->
 (KR P+tollL P+8+MRof P b) mod 4=0.
Proof.
 intros R M. unfold tollL.
 rewrite <- (MRf_eq P R), <- (KRf_eq P R), <- (UKf_eq P R).
 unfold MRf,KRf,UKf,psiE0f,PEf. lia.
Qed.
Lemma save_value G a k t m :
 0<=k -> 0<=t -> 0<=m -> 0<=a ->
 k+t+8+m<=Z.of_N G ->
 Z.of_N (Z.to_N (Z.of_N (Z.to_N (Z.of_N G-4+4*a-k-t))-4-m))=
 Z.of_N G+4*a-(k+t+8+m).
Proof. intros. rewrite !Z2N.id by lia. lia. Qed.
Lemma keep_margin P G a b :
 RegA P -> Z.of_nat P mod 4=0 -> margin P G ->
 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 frozen_high P (save P G a b).
Proof.
 intros R M [I T] A X B Y.
 pose proof (cost_merge P b R Y) as H.
 pose proof (merge_floor P b R B) as U.
 destruct (costs_positive P (proj1 R)) as [K J].
 rewrite p4plus in U. rewrite !p4_eq in H,U.
 pose proof (lin3e38_sz.A_big P (proj1 R)) as L.
 pose proof (fees_mod P b R M) as F.
 pose proof (child_power P) as W.
 replace (2*Z.of_nat (Pnx P)+4) with (8*Z.of_nat P+20) in W by (unfold Pnx;lia).
 rewrite third_ff in T,W.
 assert (Z0:0<=MRof P b) by (clear - U;nia).
 assert (C:KR P+tollL P+8+MRof P b<=Z.of_N G) by (clear - T H L;nia).
 assert (E:Z.of_N (save P G a b)=Z.of_N G+4*a-(KR P+tollL P+8+MRof P b)).
 { rewrite <- (save_value _ _ _ _ _ K J Z0 A C). unfold save,hold,gz,MRof. cbv zeta.
   f_equal. f_equal. ring. }
 unfold frozen_high,inGZ,rN. rewrite E.
 replace (8*Z.of_nat P+21) with (8*Z.of_nat P+20+1) by lia.
 rewrite (Z.pow_add_r 2 _ 1) by (clear - M;lia). change (2^1) with 2. rewrite <- W.
 split;[clear - I F E;lia|]. clear - K J Z0 H A X T L. nia.
Qed.
End lin3e346_save.

Module lin3e348_residue.
Import lin3e9_unit lin3e9_inv lin3e214_end lin3e230_cost lin3e227_upper lin3e38_sz lin3e42_fast lin3e34_tr lin3e20_zone lin3e257_div lin3e288_reserve
 lin3e297_threshold lin3e346_save lin3e348_mod.
Local Open Scope Z_scope.
Lemma child_fee P gf :
 RegA P -> Z.of_nat P mod 4=0 -> thirdGap P gf mod 4=Z.of_N gf mod 4.
Proof.
 intros R H. unfold thirdGap. pose proof (ccUf_eq P R). unfold ccUf in *. lia.
Qed.
Lemma save_mod P G a b :
 RegA P -> Z.of_nat P mod 4=0 -> rich P G ->
 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 thirdGap P (save P G a b) mod 4=Z.of_N G mod 4.
Proof.
 intros R M T A B Y.
 pose proof (cost_merge P b R Y) as H.
 pose proof (merge_floor P b R B) as U.
 destruct (costs_positive P (proj1 R)) as [K J].
 rewrite p4plus in U. unfold rich in T.
 pose proof (fees_mod P b R M) as F.
 assert (Z0:0<=MRof P b) by (clear - U;nia).
 assert (C:KR P+tollL P+8+MRof P b<=Z.of_N G) by (clear - T H;nia).
 assert (E:Z.of_N (save P G a b)=Z.of_N G+4*a-(KR P+tollL P+8+MRof P b)).
 { rewrite <- (save_value _ _ _ _ _ K J Z0 A C). unfold save,hold,gz,MRof. cbv zeta.
   f_equal. f_equal. ring. }
 rewrite child_fee by assumption. clear - F E. lia.
Qed.
Lemma offer_mod P G a b x g u :
 RegA P -> Z.of_nat P mod 4=0 -> RegSz (Pnx P) -> rich P G ->
 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 u=thirdGap P (save P G a b)-bill P x g/15 ->
 (u-tollL (Pnx P)) mod 4=Z.of_N G mod 4.
Proof.
 intros R M S0 T A B Y E.
 pose proof (save_mod _ _ _ _ R M T A B Y) as F.
 pose proof (bill_four P x g R).
 assert (N:tollL (Pnx P) mod 4=0).
 { unfold tollL. rewrite (UK_R _ S0). unfold Pnx. lia. }
 lia.
Qed.
End lin3e348_residue.

Module lin3e350_fill.
Import lin3e42_fast lin3e38_lvl lin3e243_affine lin3e243_range lin3e244_cap lin3e244_move lin3e245_last lin3e251_loaded lin3e236_deposit lin3e230_cost
 lin3e230_tight lin3e236_fresh lin3e38_up lin3e348_residue lin3e288_reserve lin3e39_inst.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.PEc lin3e238_cross.topSix newLv lin3e9_inv.gz.
Lemma fill_mod ka r h u rs y gf :
 3<=ka -> series3 ka r h -> 5+length rs+u<=h ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 rich (front3 ka) (N.of_nat (y-2)) ->
 snd (fill3 ka r u rs y)=Some gf ->
 (thirdGap (front3 ka) gf mod 4=Z.of_nat (y-2) mod 4)%Z.
Proof.
 intros K F Len Al Rich E.
 set (d:=shift3 ka u r) in *. set (st:=freshL rs y) in *.
 pose proof (series_cap ka r h u rs F ltac:(lia)) as C.
 pose proof (proj1 (proj2 (proj1 (front_last ka d st K Al C)))) as A.
 pose proof (proj1 (next_zone ka r h u st K F ltac:(lia)
   ltac:(change (length rs+u<=h);lia) Al I)) as M.
 set (st1:=start3 ka r u rs y) in *.
 pose proof (series_cap ka r h (S u) (rsOf st1) F ltac:(unfold st1;rewrite start3_length;lia)) as T.
 pose proof (proj1 (proj2 (proj1 (front_last ka (shift3 ka (S u) r) st1 K M T)))) as B.
 change (Some (frozen (front3 ka) y (frontLast ka d st)
    (frontLast ka (shift3 ka (S u) r) st1))=Some gf) in E.
 injection E as E. rewrite <- E. pose proof (proj2 (proj2 (proj1 (front_last ka (shift3 ka (S u) r) st1 K M T)))) as U.
 assert (N:(Z.of_nat (front3 ka) mod 4=0)%Z).
 { change (Z.of_nat (PL ka 2) mod 4=0)%Z. destruct (PL_mod4 ka 1). lia. }
 rewrite <- (nat_N_Z (y-2)).
 exact (save_mod (front3 ka) (N.of_nat (y-2)) _ _ (regA_PL ka 2 K) N Rich A B U).
Qed.
End lin3e350_fill.

Module lin3e351_transfer.
Import lin3e233_mark lin3e233_train lin3e233_end lin3e233_pass lin3e232_odd lin3e233_middle lin3e233_word lin3e243_rear lin3e197_span lin3r_rules
 lin3t_round lin3b1_jump lin3e107_cfold lin3e194_cut lin3e190_merge lin3e247_train lin3e82_tok lin3e247_paid lin3e351_odd lin3e351_mass lin3e93_sweep.
Local Open Scope nat_scope.
Lemma transfer n q s G m b l r :
 let p:=span4 n in let I:=atOdd q s G in let F:=FO q t1 in
 let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s m (N.to_nat G) in let st:=lin3e233_end.after3 q p I (paid4 p) in
 scales3 q p -> lin3e233_middle.middle q I -> oddHit q j h (shortOdd q s G) ->
 (s<=maxSN F)%N -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 exists W Z u X,
 Rep (firstOdd q I) X (N.of_nat h) /\ Rep st W Z /\
 u+clS st W+N.to_nat Z=B-(cellsFN F j+h)+clS (firstOdd q I) X+h+olen1 (lastObj p (paid4 p)) /\
 full KE [] W u (N.to_nat Z+(b-paid4 p))=B+olen1 (lastObj p b) /\
 scene F j l (B-(cellsFN F j+h)) h (lin3e243_rear.far3 n b r) -[tm]->*
 cfgS st W l u ([S0]^^(N.to_nat Z) *> rest5 p b r).
Proof.
 intros p I F U j h B st A M H S0a T.
 pose proof (paid4_eq p) as E.
 assert (L:lin3e243_rear.far3 n b r=lin3e243_rear.far3 n (paid4 p) (rest5 p b r)).
 { unfold lin3e243_rear.far3,lin3e197_span.behind,rest5. rewrite <-zsplit.
   replace (paid4 p+(b-paid4 p)) with b by lia. reflexivity. }
 destruct (odd_exact q j h s G ltac:(destruct A;lia) H M) as (X & R & Cells & C).
 destruct (vobjXC_ok _ _ _ (end3 q p I (paid4 p) A M (Z.eq_le_incl _ _ (eq_sym E)))
    X _ R l (B-(cellsFN F j+h)) (rest5 p b r)) as (W & Z & u & Y & Run & D).
 rewrite Nat2N.id in Run,D.
 exists W,Z,u,X. split;[exact R|]. split;[exact Y|]. split;[exact D|]. split.
 - pose proof (fits_stop F s m (N.to_nat G) (or_intror eq_refl) S0a) as Fit.
   change (cellsFN F j+h<=B) in Fit.
   change (clS (firstOdd q I) X=cellsFN F j) in Cells.
   change (u+cl KE [] W+N.to_nat Z=B-(cellsFN F j+h)+clS (firstOdd q I) X+h+olen1 (lastObj p (paid4 p))) in D.
   unfold full,lastObj in *. cbn [olen1] in *. rewrite !Nat2N.id in D |- *. lia.
 - unfold F. rewrite L,C,tail4. exact Run.
Qed.
End lin3e351_transfer.

Module lin3e351_track.
Import lin3e221_loop lin3e233_train lin3e233_end lin3e233_pass lin3e232_odd lin3e233_middle lin3e233_word lin3e243_rear lin3e245_fire lin3r_rules
 lin3t_round lin3b1_jump lin3e107_cfold lin3e194_cut lin3e190_merge lin3e246_phase lin3e246_stop lin3e247_train lin3e213_contact lin3e247_move
 lin3e247_paid lin3e249_guard lin3e249_room lin3e249_fall lin3e247_value lin3e351_transfer lin3e93_sweep.
Local Open Scope nat_scope.
Definition tracked5 q p b v dst l s m G :=
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in let I:=atOdd q s G in
 let st:=lin3e233_end.after3 q p I (paid4 p) in
 let D:=debt5 q p I b in let f:=size5 q p in
 oddHit q j h (shortOdd q s G) /\ lin3e233_middle.middle q I /\
 exists W Z u X,
 let B':=full KE [] W u (N.to_nat Z+(b-paid4 p)) in
 Rep (firstOdd q I) X (N.of_nat h) /\ Rep st W Z /\
 u+clS st W+N.to_nat Z=B-(cellsFN F j+h)+clS (firstOdd q I) X+h+olen1 (lastObj p (paid4 p)) /\
 B'=B+olen1 (lastObj p b) /\ ready f D B' /\ exists a, (2<=a)%N /\ Z.of_N a=token5 f v D B' /\
 dst=overflow5 l (final5 (v+f)) a.
Theorem track5 n N k i t m l r a w b v c :
 let ka:=level n in let q:=fourthSize ka in let p:=span4 n in
 scales5 (size5 q p) v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 FourthState ka N k i t m l r a w
   (stoppedOdd q (lin3e243_rear.far3 n b (lin3e52_even.fzV (S v) 0inf)) c) ->
 exists dst, c -[tm]->* dst /\ FourthState ka N k i t m l r a w (tracked5 q p b v dst).
Proof.
 intros ka q p K T H.
 refine (move4 _ _ _ _ _ _ _ _ _ _ (stoppedOdd q _) (tracked5 q p b v) c _ H).
 intros L s m0 G S0a (Hit & M & ->).
 destruct (transfer n q s G (N.to_nat m0) b L (lin3e52_even.fzV (S v) 0inf)
   (proj2 (train_scale4 n)) M Hit S0a T) as (W & Z & u & X & RX & R & C & E & Run).
 destruct (contact5 q p _ b W Z u L (lin3e52_even.fzV (S v) 0inf)
    (proj2 (train_scale4 n)) M T R) as (Ready & Step).
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q s G) b))).
 { unfold value,debt5. rewrite Z.sub_add.
   exact (signal_band q p _ b (proj2 (train_scale4 n)) M (proj2 T)). }
 destruct (overflowV _ _ _ _ L K Band Ready) as (a' & Ge & Eq & End).
 eexists. split.
 - exact (evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ Step (progress_evstep _ _ _ End))).
 - split;[exact Hit|]. split;[exact M|]. exists W,Z,u,X.
   split;[exact RX|]. split;[exact R|]. split;[exact C|]. split;[exact E|]. split;[exact Ready|].
   exists a'. exact (conj Ge (conj Eq eq_refl)).
Qed.
End lin3e351_track.

Module lin3e353_over.
Import lin3e9_inv lin3e224_cross lin3e227_relay lin3e213_train lin3e229_test lin3e230_cost lin3e232_short lin3e232_odd lin3e233_word lin3e233_middle
 lin3e233_pass lin3e234_scale lin3e234_paid lin3e234_down lin3e221_loop lin3e234_fall lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi
 lin3b2_rle lin3e107_cfold lin3e190_merge lin3e194_cut lin3e224_rear lin3e227_start lin3e230_cross lin3e230_fire lin3e20_asc lin3e229_facts
 lin3e223_place lin3e20_zone lin3e351_odd lin3e351_mass lin3e353_cancel lin3e236_measure lin3e236_deposit lin3e233_end lin3e232_psi lin3e232_high
 lin3e230_loop lin3e98_frz0 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition preciseOver n N k i t l st y b r dst :=
 let ka:=level n in let P:=upperP ka in let d:=balanceAt ka i t in
 let q:=third ka in let p:=span3 n in let F:=FO q t1 in
 exists rs g gf u x Bs rho m s inc,
 let G:=Z.to_N (thirdGap P gf) in let h:=N.to_nat G in
 let U:=offset F s h in let j:=stopAt F U in let z:=remGap F U in
 let B:=mass F s (N.to_nat (inc+m)) h in
 let I:=atOdd q s G in let l':=relayLeft ka N k i t l in
 st=(rs,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight i) (twoExtra t) u x /\
 labelsU ka d rs u x Bs /\ ge2 Bs /\ measured ka (highLast ka d st) g rho m s inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\ oddHit q j z (shortOdd q s G) /\
 lin3e233_middle.middle q I /\
 exists a X amount,
 let tail:=evenRemain n I b in let f:=even3 n in
 Rep (firstOdd q I) X (N.of_nat z) /\
 amount=(B-(cellsFN F j+z))+clS (firstOdd q I) X+z+olen1 (lastObj p (paid3 n))+(b-paid3 n) /\
 (Z.of_N a=5+Z.of_nat amount+evenValue n I b+lin3e190_merge.bias [] f tE)%Z /\
 (2<=a)%N /\ (8*p4 f<=Z.of_nat tail)%Z /\
 ((Z.of_N a+Z.of_nat tail-Z.of_nat (Nfz (depositSize n))) mod 4=(Z.of_nat B+Z.of_nat b) mod 4)%Z /\
 dst=overflow3 l' Bs f a tail r.
Theorem precise_down n N k i t l Rt st y b r c w :
 let ka:=level n in let d:=balanceAt ka i t in
 tailAt n (paid3 n) (lin3e234_paid.far3 n b r)=den Rt 0inf -> paid3 n<=b ->
 (16*p4 (even3 n)<=Z.of_nat b)%Z ->
 passesU ka w d st -> tooShort ka st -> smallWindow ka d st ->
 MeasuredAt ka N k i t l Rt st y c ->
 exists dst, c -[tm]->+ dst /\ preciseOver n N k i t l st y b r dst.
Proof.
 intros ka d Rear Paid High Pass Short Win
  (rs & g & gf & u & x & Bs & rho & m & s & inc & E & C & L & T & Me & V & ->).
 pose proof (proj1 Me) as J.
 assert (K:3<=ka) by (unfold ka,level;lia).
 subst st. destruct Pass as (Y & Limit & _).
 pose proof (fired_large _ _ _ _ _ _ _ K J Limit) as P.
 assert (F:(0<=thirdGap (upperP ka) gf)%Z) by (clear - V;lia).
 pose proof (fired_middle ka _ _ _ _ _ _ gf K J Y Win F Short) as M.
 change (2*thirdGap (upperP ka) gf<p4 (third ka))%Z in Short.
 assert (D:(Z.of_N (Z.to_N (thirdGap (upperP ka) gf))<psi (FO (third ka) tE) s)%Z).
 { rewrite Z2N.id by exact F. clear - Short P. lia. }
 destruct (stop_odd (Pnx (upperP ka)) s (inc+m)%N _ (proj1 J) D) as (Hit & Run).
 set (l':=ls (relayLeft ka N k i t l) (btoks Bs)).
 specialize (Run l' (den Rt 0inf)).
 pose proof (proj2 (train_scale n)) as Scale. fold ka in Scale.
 set (G:=Z.to_N (thirdGap (upperP ka) gf)) in *.
 set (q:=third ka) in *.
 set (I:=atOdd q s G) in *.
 set (f:=FO q t1).
 set (B:=mass f s (N.to_nat (inc+m)) (N.to_nat G)).
 set (j:=stopAt f (offset f s (N.to_nat G))).
 set (z:=remGap f (offset f s (N.to_nat G))).
 destruct (odd_exact q j z s G ltac:(clear - Scale;destruct Scale;lia) Hit M)
   as (X & RX & Cells & Scene).
 destruct (vobjXC_ok _ _ _ (end3 q (span3 n) I (paid3 n) Scale M (Z.eq_le_incl _ _ (eq_sym (paid3_eq n))))
   X _ RX l' (B-(cellsFN f j+z)) (lin3e234_paid.far3 n b r))
   as (W & Z & v & R & Walk & Balance).
 rewrite Nat2N.id in Walk,Balance.
 destruct (down3 n I b W Z v M High R (relayLeft ka N k i t l) Bs r)
   as (a & Ge & Tail & Price & End).
 assert (Obj:scene f j l' (B-(cellsFN f j+z)) z (den Rt 0inf) -[tm]->*
    cfgS (lin3e233_end.after3 q (span3 n) I (paid3 n)) W l' v
    ([S0]^^(N.to_nat Z) *> lin3e234_paid.far3 n b r)).
 { unfold f. rewrite <-Rear,Scene,tail3. exact Walk. }
 eexists. split;[exact (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run Obj) End)|].
 exists rs,g,gf,u,x. exists Bs,rho,m,s,inc.
 split;[reflexivity|]. split;[exact C|]. split;[exact L|]. split;[exact T|].
 split;[exact Me|]. split;[exact V|]. split;[exact Hit|]. split;[exact M|].
 set (amount:=full KE [] W v (N.to_nat Z+(b-paid3 n))) in *.
 change (v+cl KE [] W+N.to_nat Z=
   B-(cellsFN f j+z)+clS (firstOdd q I) X+z+olen1 (lastObj (span3 n) (paid3 n))) in Balance.
 exists a,X,amount. split;[exact RX|]. split.
 - unfold amount,full. rewrite Nat.add_assoc. exact (f_equal (fun x=>x+(b-paid3 n)) Balance).
 - split;[exact Price|]. split;[exact Ge|]. split;[exact Tail|]. split;[|reflexivity].
   assert (Fits:cellsFN f j+z<=B) by exact (fits_stop f s (N.to_nat (inc+m)) (N.to_nat G) (or_intror eq_refl) (proj1 J)).
   assert (Sum:amount=B+olen1 (lastObj (span3 n) b)).
   { unfold amount,full. rewrite Nat.add_assoc. rewrite Balance.
     change (clS (firstOdd q I) X=cellsFN f j) in Cells. rewrite Cells.
     unfold lastObj. cbn [olen1]. rewrite !Nat2N.id. clear - Fits Paid. lia. }
   rewrite Sum in Price. pose proof (four_pos (even3 n)).
   exact (overflow_sum n I b a B ltac:(clear - Tail H;lia) Price).
Qed.
End lin3e353_over.

Module lin3e333_marker.
Import lin3e330_generate lin3e111_item lin3e123_tg lin3e123_chk lin3e330_five lin3e333_return.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition fast_gap ka h f :=
 (Z.to_N (fastGain ka (h+2) (S (2+f))-3)+3)%N.
Lemma five_marker : gapb (fast_gap 5 h5 f5) 3 62792 62793=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma classify h rho lo hi :
 gapb h rho lo hi=true -> inItB (XM h) (toIt (JMc rho lo hi)).
Proof. exact (gapb_ok h rho lo hi). Qed.
Local Opaque fastGain.
Theorem actual_marker :
 inItB (XM (start_gap 5 h5 f5)) (toIt (JMc 3 62792 62793)).
Proof.
 apply classify. rewrite numeric_gap by lia. fold (fast_gap 5 h5 f5). exact five_marker.
Qed.
End lin3e333_marker.

Module lin3e335_join.
Import lin3e51_sweepv lin3e111_item lin3e123_tg lin3e123_chk lin3e333_frozen lin3e334_five lin3e335_after String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope.
Lemma frozen_class p g : p=N.to_nat 31395 ->
 gapb g 3 125588 125589=true ->
 inItB (XO (OB p g)) (toIt (JOc (OBb 31395 3 125588 125589))).
Proof. intros E G. split; [exact E|exact (gapb_ok _ _ _ _ G)]. Qed.
Local Opaque fgap lin3e330_generate.start_gap fast_after5.
Theorem actual_frozen : frozen_ok placed5.
Proof.
 apply frozen_class.
 - vm_compute. reflexivity.
 - rewrite <- gap5_eq. exact frozen_number.
Qed.
Local Opaque lin3e109_gh.rrOf lin3e206_single.single lin3e330_five.runs5 lin3e96_ind.nnL.
End lin3e335_join.

Module lin3e341_actual.
Import lin3e38_lvl lin3e11_inv lin3e20_zone lin3e319_cut lin3e316_place lin3e341_stored.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma unpack_two xs G ys H a b Rt :
 behind row5 [high5] (xs,G,None,None) [(ys,H,Some a,Some b)] 14 Rt =
 trailRuns (gapsOf (PL 5 2) (skipn 14 xs)++[G])
  (trailRuns (gapsOf (PL 5 3) ys++[H]) (runsA (PL 5 3) (Some a) (runsB (PL 5 3) (Some b) Rt))).
Proof. reflexivity. Qed.
Local Opaque lin3e41_tow.InvLd lin3e336_rows.marks_ok behind lin3e123_tg.inGZ.
End lin3e341_actual.

Module lin3e341_back.
Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_budget lin3e258_forecast lin3e259_shape lin3e283_scheme String lin3e319_cut lin3e336_rows
 lin3e255_clock lin3e38_lvl lin3e339_middle lin3e11_inv lin3e341_stored.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition Back st es ts top :=
 es=[high5] /\ exists xs G ys H a b,
 let hi:lst:=(ys,H,Some a,Some b) in
 st=(xs,G,None,None) /\ ts=[hi] /\ brief hi=top /\
 List.length xs=24 /\ List.length ys=5 /\
 marks_ok (PL 5 2) (gapsOf (PL 5 2) (skipn 14 xs)) /\
 marks_ok (PL 5 3) (gapsOf (PL 5 3) ys) /\
 TInv [row5;high5] [st;hi].
Local Opaque InvLd marks_ok.
Theorem back195 low st es ts top :
 es=[high5] -> List.length low=1 ->
 TowD stack5 ->
 scheduled stack5 (List.app low (st::ts)) stamp5 195 top ->
 TInv stack5 (List.app low (st::ts)) ->
 Back st es ts top.
Proof.
 intros E L D X T.
 destruct low as [|s [|s' low]];try discriminate L.
 destruct ts as [|hi ts];[exact (False_rect _ (proj2 (proj2 X)))|].
 destruct X as [_ [(_ & A & M) [(_ & C & N0) [-> J]]]].
 rewrite brief_phase in A,C. rewrite marker_brief in M,N0.
 change (digit st=0) in A. change (digit hi=3) in C.
 change (List.length (rsOf st)=24) in M. change (List.length (rsOf hi)=5) in N0.
 pose proof (proj2 (proj2 T)) as I0.
 pose proof (proj2 (proj2 D)) as D0.
 pose proof (stored_marks row5 st (regPL 5 2 ltac:(clear;lia)) res_middle
    (proj1 D0) (proj1 I0)) as B.
 pose proof (stored_marks high5 hi (regPL 5 3 ltac:(clear;lia)) high_res
    (proj1 (proj2 (proj2 D0))) (proj1 (proj2 (proj2 I0)))) as U.
 split;[exact E|].
 destruct st as [[[xs G] [g|]] [gf|]];try discriminate A.
 destruct hi as [[[ys H] [a|]] [b|]];try discriminate C.
 exists xs,G,ys,H,a,b. exact (conj eq_refl (conj eq_refl (conj J (conj M (conj N0
  (conj (trim_marks _ _ 14 B) (conj U I0))))))).
Qed.
End lin3e341_back.

Module lin3e343_return.
Import lin3e257_budget String lin3e340_class lin3e38_lvl lin3e343_read lin3e341_back.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition PaidBack st es ts top :=
 Back st es ts top /\ mark (PL 5 3) (stored (brief st)).
Local Opaque mark stored brief report lin3e313_peel.next_cash lin3e283_scheme.rows_at Back lin3e137_cnt.cntA lin3e316_turn.changed
 lin3e316_place.place_guard lin3e283_live.DatedInv.
End lin3e343_return.

Module lin3e344_last.
Import lin3e0_fastphi lin3e38_lvl lin3e11_inv lin3e20_zone lin3e323_base lin3e319_cut lin3e336_rows lin3e336_front lin3e316_place lin3e340_item
 lin3e342_mix lin3e344_train lin3e344_word lin3e341_actual lin3e341_stored lin3e343_return lin3e340_class lin3e257_budget lin3e41_tow.
Local Open Scope bool_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition Charges P (v:lin3e257_budget.fields) :=
 let '(_,_,x,y):=v in
 match x,y with Some a,Some b=>end_high P a /\ frozen_high P b | _,_=>False end.
Lemma high_head d ys H a b :
 InvLd d (ys,H,Some a,Some b) -> H=(6*LpF (dP d))%N.
Proof. intros [_ [E _]]. exact E. Qed.
Lemma last_rows U P xs G ys a b Rt :
 1<=P -> marks_ok U xs -> mark P G -> marks_ok P ys ->
 length xs=10 -> length ys=5 -> end_high P a -> frozen_high P b ->
 rest_classes last_one Rt ->
 rest_classes (high_item U P 10 6::high_word P::last_one)
  (trailRuns (xs++[G]) (trailRuns (ys++[(6*LpF P)%N])
   (runsA P (Some a) (runsB P (Some b) Rt)))).
Proof.
 intros B X M Y N W A F Z0.
 assert (T:marks_ok P (G::ys)) by (constructor;assumption).
 pose proof (put_train _ _ _ _ _ _ _ B X T A (put_word _ _ _ _ F Z0)) as E.
 cbn [length] in E. rewrite N,W,one_mark in E.
 rewrite !split_trail. exact E.
Qed.
Local Opaque marks_ok mark high_word high_item rest_classes behind.
Theorem ends_paid st es ts top Rt :
 PaidBack st es ts top -> Charges (PL 5 3) top -> rest_classes last_one Rt ->
 rest_classes final_three (behind row5 es st ts 14 Rt).
Proof.
 intros [[-> (xs & G & ys & H & a & b & -> & -> & <- & L & M & X & Y & V)] W] [A F] Z0.
 pose proof (high_head high5 ys H a b (proj1 (proj2 (proj2 V)))) as E.
 rewrite unpack_two,E,identify120,identify119. change (dP high5) with (PL 5 3).
 assert (B:1<=PL 5 3) by (pose proof (proj1 (regPL 5 3 ltac:(clear;lia)));lia).
 exact (last_rows _ _ _ _ _ _ _ _ B X W Y
  ltac:(unfold gapsOf;rewrite length_map,length_skipn,L;reflexivity)
  ltac:(unfold gapsOf;rewrite length_map;exact M) A F Z0).
Qed.
End lin3e344_last.

Module lin3e345_class.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e263_scheme lin3e259_index lin3e258_scale lin3e257_jump String lin3e271_full lin3e288_class
 lin3e336_rows lin3e42_fast lin3e290_peak lin3e344_train lin3e257_peak lin3e257_forget lin3e345_three lin3e345_cost.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition HighA P (v:lin3e257_budget.fields) :=
 let '(_,_,x,y):=v in
 match x,y with Some g,Some _=>end_high P g | _,_=>False end.
Lemma train_band d b c :
 LvD d -> RegA (dP d) -> residues d -> valid_exit d b -> valid_exit d c ->
 end_high (dP d) (train_cost (dP d) b c).
Proof.
 intros D R [M [_ X]] [B [Y J]] [_ [Z0 K]].
 pose proof (max_width d D) as W.
 exact (end_band _ b c _ R M (X _ B) Y Z0 ltac:(lia) ltac:(lia) (train_price d b c D Y Z0)).
Qed.
(* before the next line, so that train_cost and sizeTest can be opened *)
Lemma triple_class d r v :
 phaseR v=0%nat ->
 end_high (dP d) (train_cost (dP d)
   (sizeTest d (atR d 1 (r,v))) (sizeTest d (atR d 2 (r,v)))) ->
 HighA (dP d) (snd (jumpR d r v 3)).
Proof.
 destruct v as [[[n G] [a|]] [b|]];try discriminate. intros _ H.
 (* open only the three steps; the numbers stay closed *)
 unfold train_cost,sizeTest,jumpR,atR,moveR in *.
 cbn [Nat.ltb Nat.leb Nat.iter nat_rect fst snd localNext markers] in *.
 unfold HighA. exact H.
Qed.
Local Opaque train_cost end_high sizeTest lin3e257_gate.outR.
Theorem high_three d r s mode Q :
 LvD d -> RegA (dP d) -> residues d -> fixedClass d ->
 InvLd d s -> Firstd d r (rsOf s) -> dated mode Q (brief s) ->
 clockAt Q=0%nat -> fits_at d mode Q r 3 ->
 HighA (dP d) (snd (jumpR d r (brief s) 3)).
Proof.
 intros D R B K I0 F A C J.
 pose proof (eq_trans (proj1 (proj2 A)) C) as E.
 pose proof (proj2 (last_test d mode Q r (brief s) 3 D A) J) as M.
 destruct (exits_three _ _ _ D K I0 F E M) as [X Y].
 exact (triple_class d r _ E (train_band d _ _ D R B X Y)).
Qed.
End lin3e345_class.

Module lin3e345_high.
Import lin3e41_tow lin3e259_block lin3e283_scheme lin3e283_live lin3e259_index lin3e257_measured lin3e258_scale lin3e283_age lin3e313_column
 lin3e287_test lin3e257_jump lin3e312_block lin3e312_dates lin3e284_shelf lin3e288_profile lin3e312_cut String lin3e315_witness lin3e319_cut
 lin3e336_rows lin3e42_fast lin3e38_lvl lin3e312_cycle lin3e221_start lin3e341_stored lin3e343_before lin3e290_peak lin3e345_class.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma third_read d f h z Q r top ss n :
 scheduled [d;f;h] ss z Q top -> witnessed (h,r,n) ss 2 ->
 fixedClass h -> RegA (dP h) -> residues h ->
 clockAt (age (over z) (age z Q))=0 ->
 fits_at h (source (over (over z))) (age (over z) (age z Q)) r 3 ->
 HighA (dP h) (snd (jumpR h r top 3)).
Proof.
 intros X [D [u [N [I0 [F M]]]]] K R B C J.
 destruct ss as [|s [|st [|hi ts]]];try discriminate N.
 injection N as <-. destruct X as [_ [_ [A [_ <-]]]].
 exact (high_three h r hi _ _ D R B K I0 F A C J).
Qed.
Local Opaque lin3e137_cnt.cntA currentR jumpR fits_at lin3e259_origin.incoming rows_at.
Theorem charge144 l Rt top c :
 DatedInv 1 count5 l Rt stack5 8 stamp5 144 top c ->
 HighA (PL 5 3) (out5 top).
Proof.
 intro T.
 pose proof (dated_budget 1 count5 l Rt stack5 8 stamp5 144 top c T) as J.
 unfold count5 in J.
 pose proof (shelf_ok 1 true 144 8 1 14 15 0 3 12 13 3 1 (entry_count 1 1 1) J) as L.
 pose proof (dated_witness 2 (standard 5 3 3 0) 1 count5 l Rt 8 stamp5 144 top c 2
  (ex_intro _ 3 eq_refl) L T (le_n 2)) as W.
 pose proof (cycle_numbers 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 51 T) as Z0.
 cbv zeta in Z0. rewrite num144 in Z0.
 pose proof (proj2 Z0 (proj1 first_miss)) as Size.
 pose proof (proj2 (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 L))))))) as K.
 exact (third_read (lowD 5 3) row5 high5 stamp5 144
  (first_input row5 (over stamp5) 36 (first_input (lowD 5 3) stamp5 144 (currentR 5 8 144)))
   top (rows_at stack5 stamp5 144 (currentR 5 8 144) top) 3
   (proj1 T) W K (regA_PL 5 3 ltac:(clear;lia)) high_res eq_refl (proj2 (proj2 Size))).
Qed.
End lin3e345_high.

Module lin3e345_join.
Import String lin3e344_last lin3e344_word lin3e345_class.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Local Opaque lin3e283_live.DatedInv lin3e259_block.currentR lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice
 lin3e316_turn.changed lin3e316_place.place_guard lin3e327_plan.five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA lin3e259_block.indexAt
 lin3e259_block.waitingAt lin3e96_ind.Lres lin3e326_suffix.last_left lin3e334_record.emitted lin3e324_schedule.prefix5 lin3e96_ind.nnL
 lin3e330_generate.start_gap lin3e330_generate.generated lin3e108_l1s.trlG lin3e94_trunc.TrS lin3e338_stack.tail5 lin3e338_stack.all6
 lin3e337_keep.Keep lin3e337_keep.leftover lin3e337_keep.rest_row lin3e316_place.behind lin3e341_back.Back.
Definition HighB P (v:lin3e257_budget.fields) :=
 let '(_,_,_,y):=v in match y with Some b=>frozen_high P b | _=>False end.
Lemma both_high P v : HighA P v -> HighB P v -> Charges P v.
Proof. destruct v as [[[n G] [a|]] [b|]]; intros A B;try contradiction;exact (conj A B). Qed.
Local Opaque lin3e206_single.single lin3e338_six.below_six lin3e336_front.rest_classes lin3e343_return.PaidBack Charges.
End lin3e345_join.

Module lin3e346_four.
Import lin3e41_tow lin3e38_up lin3e257_gate lin3e257_budget lin3e257_counts lin3e228_free lin3e258_scale String lin3e288_class lin3e289_part
 lin3e257_peak lin3e257_forget lin3e345_slot lin3e345_three.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque sizeTest scaleR valid_exit InvLd Firstd.
Lemma exits_four d r s :
 LvD d -> fixedClass d -> InvLd d s -> Firstd d r (rsOf s) ->
 phaseR (brief s)=0%nat -> maximum d 4 r (brief s) ->
 valid_exit d (sizeTest d (atR d 1 (r,brief s))) /\
 valid_exit d (sizeTest d (atR d 2 (r,brief s))) /\
 valid_exit d (sizeTest d (atR d 3 (r,brief s))).
Proof.
 intros L K H R A M.
 pose proof (earlier _ _ _ _ L (input_nonneg _ _ _ L H R) M) as Y.
 destruct (open_slot _ _ _ L K H R (earlier_slot s ltac:(rewrite A;lia)) (Y O ltac:(lia)))
    as (s1 & H1 & R1 & E1).
 assert (J:atR d 1 (r,brief s)=(scaleR d r,brief s1)) by (rewrite E1;reflexivity).
 assert (P:hasSpace s1).
 { apply earlier_slot. rewrite E1. destruct (brief s) as [[[n G] [g|]] [h|]];try discriminate.
   change (1<3)%nat;lia. }
 pose proof (Y 1%nat ltac:(lia)) as W. rewrite J in W.
 split;[rewrite J;exact (valid_size _ _ _ L H1 R1 W)|].
 destruct (open_slot _ _ _ L K H1 R1 P W) as (s2 & H2 & R2 & E2).
 assert (U:atR d 2 (r,brief s)=(scaleR d (scaleR d r),brief s2)) by (rewrite E2,E1;reflexivity).
 pose proof (Y 2%nat ltac:(lia)) as Z0. rewrite U in Z0 |- *.
 split;[exact (valid_size _ _ _ L H2 R2 Z0)|].
 assert (P2:hasSpace s2).
 { apply earlier_slot. rewrite E2,E1. destruct (brief s) as [[[n G] [g|]] [h|]];try discriminate.
   change (2<3)%nat;lia. }
 destruct (open_slot _ _ _ L K H2 R2 P2 Z0) as (s3 & H3 & R3 & E3).
 assert (U3:atR d 3 (r,brief s)=(scaleR d (scaleR d (scaleR d r)),brief s3))
   by (rewrite E3,E2,E1;reflexivity).
 pose proof (Y 3%nat ltac:(lia)) as Z3. rewrite U3 in Z3 |- *.
 exact (valid_size _ _ _ L H3 R3 Z3).
Qed.
End lin3e346_four.

Module lin3e346_reset.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_counts lin3e257_div lin3e263_scheme lin3e259_index lin3e258_scale String lin3e271_full
 lin3e288_class lin3e336_rows lin3e42_fast lin3e290_peak lin3e257_peak lin3e257_forget lin3e346_margin lin3e300_group lin3e346_four.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition Reserve P (v:lin3e257_budget.fields) :=
 let '(_,G,_,_):=v in margin P G.
Lemma paid_margin d b c x :
 LvD d -> RegA (dP d) -> residues d ->
 valid_exit d b -> valid_exit d c -> valid_exit d x -> b<=x ->
 margin (dP d) (Z.to_N (token (dP d) x (train_cost (dP d) b c))-2)%N.
Proof.
 intros D R [P [_ U]] [M [B _]] [_ [C Y]] [K [_ X]] Z0.
 pose proof (max_width _ D) as W.
 exact (child_margin _ b c x _ R P (U b M) (U x K) (conj B Z0) C
    ltac:(clear - K M W X;lia) ltac:(clear - K M W Y;lia) (train_price d b c D B C)).
Qed.
Local Opaque margin lin3e257_gate.outR token.
Lemma after_four d r v :
 let x:=fun i=>sizeTest d (atR d i (r,v)) in
 phaseR v=0%nat ->
 margin (dP d) (Z.to_N (token (dP d) (x 3%nat) (train_cost (dP d) (x 1%nat) (x 2%nat)))-2)%N ->
 Reserve (dP d) (new_top d r v).
Proof. destruct v as [[[n G] [a|]] [b|]];try discriminate. intros x _ H. exact H. Qed.
Theorem high_four d r s mode Q :
 LvD d -> RegA (dP d) -> residues d -> fixedClass d ->
 InvLd d s -> Firstd d r (rsOf s) -> dated mode Q (brief s) ->
 clockAt Q=0%nat -> fits_at d mode Q r 4 ->
 Reserve (dP d) (new_top d r (brief s)).
Proof.
 intros D R B K I0 F A C J.
 pose proof (eq_trans (proj1 (proj2 A)) C) as E.
 pose proof (proj2 (last_test d mode Q r (brief s) 4 D A) J) as M.
 destruct (exits_four _ _ _ D K I0 F E M) as [X [Y Z0]].
 exact (after_four d r _ E (paid_margin d _ _ _ D R B X Y Z0
   (peak d _ 1 3 (proj1 (proj2 D)) (input_nonneg _ _ _ D I0 F) ltac:(lia)))).
Qed.
End lin3e346_reset.

Module lin3e346_frozen.
Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_counts lin3e283_scheme lin3e263_scheme lin3e259_index lin3e258_scale lin3e283_age
 lin3e313_column lin3e257_jump String lin3e288_class lin3e336_rows lin3e42_fast lin3e289_part lin3e290_peak lin3e257_peak lin3e257_forget
 lin3e345_three lin3e346_save lin3e346_reset lin3e345_join.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma third_row d f h z Q r top ss n :
 scheduled [d;f;h] ss z Q top -> witnessed (h,r,n) ss 2 ->
 LvD h /\ exists u, brief u=top /\ InvLd h u /\ Firstd h r (rsOf u) /\
 dated (source (over (over z))) (age (over z) (age z Q)) (brief u).
Proof.
 intros X [D [u [N [I0 [F M]]]]].
 destruct ss as [|s [|st [|hi ts]]];try discriminate N.
 injection N as <-. destruct X as [_ [_ [A [_ <-]]]].
 split;[exact D|]. exists hi. exact (conj eq_refl (conj I0 (conj F A))).
Qed.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR lin3e346_margin.margin lin3e344_word.frozen_high.
Lemma after_three d r v :
 let x:=fun i=>sizeTest d (atR d i (r,v)) in
 phaseR v=0%nat -> LvD d -> RegA (dP d) -> residues d -> Reserve (dP d) v ->
 valid_exit d (x O) -> valid_exit d (x 1%nat) ->
 HighB (dP d) (snd (jumpR d r v 3)).
Proof.
 destruct v as [[[n G] [a|]] [b|]];try discriminate.
 intros x _ D R [M _] H [_ [X A]] [_ [Y B]].
 pose proof (max_width d D) as W.
 exact (keep_margin _ G (x O) (x 1%nat) R M H X ltac:(lia) Y ltac:(lia)).
Qed.
Theorem frozen_three d r s mode Q :
 LvD d -> RegA (dP d) -> residues d -> fixedClass d ->
 InvLd d s -> Firstd d r (rsOf s) -> dated mode Q (brief s) ->
 clockAt Q=0%nat -> fits_at d mode Q r 3 ->
 Reserve (dP d) (brief s) -> HighB (dP d) (snd (jumpR d r (brief s) 3)).
Proof.
 intros D R B K I0 F A C J V.
 pose proof (eq_trans (proj1 (proj2 A)) C) as E.
 pose proof (proj2 (last_test d mode Q r (brief s) 3 D A) J) as M.
 destruct (exits_three _ _ _ D K I0 F E M) as [X Y].
 pose proof (earlier _ _ _ _ D (input_nonneg _ _ _ D I0 F) M O ltac:(lia)) as U.
 exact (after_three d r _ E D R B V (valid_size _ _ _ D I0 F U) X).
Qed.
End lin3e346_frozen.

Module lin3e348_offer.
Import lin3e38_up lin3e227_upper lin3e38_sz lin3e42_fast lin3e41_tow lin3e20_zone lin3e292_room lin3e288_reserve lin3e257_budget lin3e257_forget
 lin3e257_peak lin3e257_jump lin3e257_counts lin3e288_class lin3e287_limit lin3e297_offer lin3e348_amount lin3e348_residue lin3e93_sweep.
Local Open Scope Z_scope.
Definition settles P p u :=
 let A:=p4 (p+S (Pnx P)) in
 (u-tollL (Pnx P)) mod 4=1 /\ 256*A<=u-tollL (Pnx P)<=512*A.
Local Opaque sizeTest nonneg collision.
Lemma offer_paid d r row j G p :
 let s:lin3e257_budget.fields:=(j,G,None,None) in
 let P:=dP d in let q:=S (Pnx P) in
 LvD d -> RegA P -> Z.of_nat P mod 4=0 -> RegSz (Pnx P) ->
 InvLd d row -> Firstd d r (rsOf row) -> brief row=s ->
 prices d 1 r s -> rich P G -> separation q p -> window4 p q G ->
 settles P p (new_offer d r s).
Proof.
 intros s P q D R M S0 H F E Pay T Sep W.
 pose proof (paid_offer _ _ _ _ _ D R H F E Pay) as Limit.
 split;[|exact (offer_bounds _ _ _ _ S0 Sep W Limit)].
 destruct Pay as [U C]. specialize (C 0%nat (le_n _)).
 change (sizeTest d (jumpR d r s 3)<=dM d) in U.
 change (collision d (jumpR d r s 3)) in C.
 pose proof (proj1 (proj2 D)) as L. rewrite jump_exact in U,C by exact L.
 pose proof (input_nonneg _ _ _ D H F) as N0. rewrite E in N0.
 pose proof (peak d (r,s) 0 1 L N0 ltac:(lia)) as A.
 pose proof (peak d (r,s) 1 3 L N0 ltac:(lia)) as B.
 assert (V:valid_exit d (sizeTest d (r,s))).
 { rewrite <-E. apply (valid_size d row r D H F). rewrite E.
   change (sizeTest d (atR d 0 (r,s))<=dM d). lia. }
 pose proof (proj1 (proj2 V)) as Pos.
 change (0<=sizeTest d (atR d 0 (r,s))) in Pos.
 pose proof (max_width d D) as Width.
 destruct (offer_formula d r j G C) as [_ Eq].
 fold s P in Eq. rewrite <- (proj2 W).
 exact (offer_mod P G (sizeTest d (atR d 0 (r,s))) (sizeTest d (atR d 1 (r,s)))
   _ _ _ R M S0 T Pos ltac:(lia) ltac:(unfold P;lia) Eq).
Qed.
End lin3e348_offer.

Module lin3e406_band.
Import lin3r_rules lin3e82_word lin3e91_sweep lin3e96_ind lin3e130_ind lin3e63_step lin3e112_join lin3e36_res lin3e130_cy lin3e109_gh lin3e109_cst
 lin3e72_ind lin3e206_single lin3e105_skel lin3e395_join lin3e395_band lin3e404_measure lin3e111_item lin3e406_range lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem marked_sweep r d m Fb0 n Gx objs R cf P :
 Nat.even m=true -> single m Fb0 n Gx objs R cf ->
 range_mod r d m Fb0 (rrOf (S m + 2) (nnL m) n Gx objs R) P ->
 exists c total, cf -[tm]->+ swCfg m (SwO P 1 c) /\ swForm (SwO P 1 c) /\
 d-9*Z.of_nat P-5<=Z.of_N (aO 1 c) /\
 Z.of_N (aO 1 c)<=initial_width m Fb0+12*Z.of_nat P+65544*p4 P+7 /\
 total mod 4=r /\
 Z.of_N (aO 1 c)=initial_width m Fb0+total+p4 (S P)-4*Z.of_nat P-1.
Proof.
 intros Em (Hn1 & HI) (its & hh & If & Err & HS & Hh & HP & H1 & H2 & Hi & Mod).
 set (m0:=S m). set (l:=seqL m). set (ka:=(m0+2)%nat).
 set (nn:=(lin3e63_step.kOf l-i0K ka-1)%nat).
  destruct (measured_join m Fb0 n Gx objs R cf Em Hn1 HI) as (X & n1 & A0 & A1 & A2 & Eq & A3).
  fold m0 l ka nn in A1, A2, A3. unfold nnL in Err. rewrite Em in Err. change (rrOf ka nn n Gx objs R = itemsV its 0inf) in Err. rewrite Err in A3.
  set (h := hOf ka nn) in *.
  assert (Hm4 : 0 <= h mod 4 < 4) by (apply Z.mod_pos_bound; (clear;lia)).
  assert (HR : Rep (sEA m Fb0) X (Z.to_N (h mod 4))).
  { unfold Rep, sEA. fold m0 l ka nn. cbv zeta. fold h. split; [intro E0; subst X; discriminate A1|]. split; [exact A1|].
    split; [reflexivity|]. unfold Eh. cbn [hv]. clear - A2 Hm4 h ka l m0 nn;lia. }
 destruct (exact_sweep m (sEA m Fb0) _ _ hh P If X (Z.to_N (h mod 4)) (N.to_nat n1)
   HR (sweep_lawCY its _ _ HS) Hh HP H1) as (c1 & RR & B3 & B4 & Cap & Balance).
 replace (N.to_nat (Z.to_N (h mod 4))) with (Z.to_nat (h mod 4)) in RR by lia.
 pose proof (measured_width m Fb0 X n1 (h mod 4) A1 (proj1 Hm4) Eq) as Width.
 rewrite Nat2Z.inj_add,Width,p4S' in Cap.
 rewrite Nat2Z.inj_add,Width in Balance.
 exists c1,(Z.of_nat (ilen its)+If). split.
 2: { split;[exact B3|]. split;[clear - H2 B4;lia|]. split;[clear - Cap Hi;lia|].
      split;[exact Mod|clear - Balance;lia]. }
 unfold sEA in RR. cbn [cfgS] in RR. rewrite (endE1 X _ _ _ _ A0 A1), N2Nat.id in RR.
 exact (progress_trans _ _ _ _ A3 RR).
Qed.
End lin3e406_band.

Module lin3e406_cover.
Import String lin3e330_five lin3e334_five lin3e336_front lin3e335_join lin3e332_result lin3e333_frozen lin3e123_tg lin3e51_sweepv lin3e111_item
 lin3e123_chk lin3e342_mix lin3e342_fold lin3e333_marker lin3e123_data lin3e332_shape lin3e395_five lin3e358_cover lin3e406_items lin3e406_range.
Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Local Opaque lin3e283_live.DatedInv lin3e259_block.currentR lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice
 lin3e316_turn.changed lin3e316_place.place_guard lin3e327_plan.five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA lin3e259_block.indexAt
 lin3e259_block.waitingAt lin3e96_ind.Lres lin3e326_suffix.last_left lin3e334_record.emitted lin3e324_schedule.prefix5 lin3e96_ind.nnL
 lin3e330_generate.generated lin3e108_l1s.trlG lin3e94_trunc.TrS lin3e330_generate.start_gap fgap fsize first_gap placed5 known5 runs5.
Lemma aligned_mod b R its rr : rr=itemsV its (remainder5 placed5 R) ->
 Forall2 inItB its (map toIt known5) ->
 rest_classes after_word R -> range_mod 3%Z level_price 2 b rr (N.to_nat 16411559).
Proof.
 intros -> H (os & gs & g & D & F & S).
 set (a:=XO (OB (fsize 5) (fgap 5 h5 f5 placed5))).
 assert (J:remainder5 placed5 R=itemsV ((XM first_gap::a::os)++[XO (OA gs g)]) 0inf).
 { unfold remainder5. rewrite frozen_obj,D. apply two_items. }
 rewrite J,<-itemsV_app,app_assoc.
 rewrite <-end_mark.
 apply (marked_fold 2 b (aligned 0%Z) r5_ss 16411559 (its++XM first_gap::a::os) gs g count5_ok eq_refl).
 - rewrite perf04_lp.lp3_eq. pose proof aligned_check as K. rewrite forallb_forall in K.
   exact (K 0%Z ltac:(left;reflexivity)).
 - exact (proj1 length_tests).
 - exact (proj1 (proj2 length_tests)).
 - exact (proj2 (proj2 length_tests)).
 - exact (aligned_fz 0%Z).
 - rewrite split_aligned,map_app. apply Forall2_app;[exact H|].
 constructor; [exact actual_marker|]. constructor;[exact actual_frozen|exact F].
 - exact S.
 - lia.
Qed.
End lin3e406_cover.

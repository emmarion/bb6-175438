(* 13 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym d0_to_e12_ret e110_to_h08_path e116_to_e208_marker e126_to_e402_gate e138_to_e758_atom
 e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e208_to_e371_end e213_to_e220_choice e221_to_e613_wide e224_to_e483_uniform e227_to_e335_child
 e229_to_e233_mark e229_to_e302_slope e22_to_e55_even e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes
 e252_to_e391_range e27_to_xv8_fall e292_account_to_send e293_to_e347_tail e30_to_e40_chk e343_to_e695_law e409_to_h50_bridge e426_to_f44_endv
 e491_to_e706_join e522_to_e566_weight e52_to_e53_q3 e544_to_h24_row e547_to_h17_limit e558_to_h89_step e570_to_e617_path e583_to_e619_place
 e610_to_h07_all e714_to_x04_gap e74_to_e196_spill e77_to_perf_ta e84_to_zq_form m1_to_m2_reent.
From L3 Require lin3e623_chain.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e394_rows.
Import List lin3e233_mark lin3e277_rows lin3e276_enter lin3e258_forecast lin3e41_tow lin3e230_cost lin3r_rules lin3r_round lin3b2_rle lin3c3_marker
 lin3e20_zone lin3e257_gate lin3e257_budget lin3e20_asc lin3e276_trail lin3e9_inv lin3e279_rows lin3e394_odd lin3e359_return lin3e203_ret.
Fixpoint crossed_rows ds ss r s n l p b v0 dst {struct ds} : Prop :=
 match ds,ss with
 | d::tail,(rs,G,Some g,Some gf)::t=>
    let P:=dP d in let x:=outR d r (length rs) in
    let v:fields:=(length rs,G,Some g,Some gf) in
    exists Bs u m,
    left_labels P rs r s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
    match tail with
    | []=>t=[] /\ after_db (S (Pnx P)) p b v0 dst
                        (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf))
    | _::_=>crossed_rows tail t (forecast d r v) u m (ls l (btoks Bs)) p b v0 dst
    end
 | _,_=>False
 end.
Local Opaque after_db lin3e246_phase.stoppedOdd left_labels measured_child thirdGap.
Lemma rows_cross ds ss r s n l Rt p b v c :
 scales3 (child_size ds) (p-2) -> (power p<=Z.of_nat b)%Z ->
 mk6 *> trainE p b v=den Rt 0inf ->
 stopped_rows ds ss r s n l Rt c ->
 exists dst, c -[tm]->* dst /\ crossed_rows ds ss r s n l p b v dst.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l H B E T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & T). rewrite <-E in T.
   destruct (odd_cross (S (Pnx (dP d))) p b v c _ _ _ _ H B T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 (conj eq_refl Sent)))).
 - destruct (IH u _ _ _ _ H B E T) as (dst & Path & Sent).
   exists dst. split;[exact Path|]. exists Bs,a,m.
   exact (conj X (conj Y (conj Z0 Sent))).
Qed.
End lin3e394_rows.

Module lin3e599_cross.
Import lin3e203_ret lin3e532_budget lin3e216_room lin3e93_sweep.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
Lemma cross_budget I p f :
 p+3<=I -> creditAt I p f -> (power p<=Z.of_nat f)%Z.
Proof.
 intros A H. pose proof (compare_p4 _ _ A). unfold creditAt,power in *.
 rewrite <-!p4_eq in *. lia.
Qed.
End lin3e599_cross.

Module lin3e615_cross.
Import lin3r_rules lin3e605_split lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch lin3e41_tow lin3e233_mark lin3e366_train lin3e224_rear
 lin3e394_rows lin3e526_path lin3e91_chain lin3e401_scale lin3e599_cross lin3e233_train lin3e582_path lin3e582_step lin3e525_relay lin3e525_bridge
 lin3e279_rows lin3e203_ret lin3b2_rle lin3e93_sweep lin3e612_all lin3e615_edit lin3e529_join lin3e582_flow lin3e602_drive.
Local Opaque bigToken carryData lin3e281_clear.cleared zoneT freeAt.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma open_plan P r p z e w :
 routeAt P r true p z false e w ->
 exists d ds row ss,
 dP d=P /\ shortPath d ds row ss r /\ scales3 (child_size (d::ds)) (p-2) /\
 z=zoneT (d::ds) (row::ss) [] /\ e=sizeD (child_size (d::ds)) (p-2) /\
 w=newRows (d::ds) (row::ss) r p.
Proof.
 intro V. inversion V;subst.
 exists d,ds,row,ss. exact (conj eq_refl (conj H0 (conj H1 (conj eq_refl (conj eq_refl eq_refl))))).
Qed.
Local Opaque exitRear paidRows newRows.
Lemma drop_height a b : sizeD a b-3=z3 a b.
Proof. unfold sizeD. lia. Qed.
Local Opaque power p4 shortPath crossed_rows lin3e227_relay.balanceAt.
Definition delivered n bare j Q p e f w c :=
 let k:=level n in let r:=atDate k Q in
 exists d ds row ss u x,
 shortPath d ds row ss r /\ scales3 (child_size (d::ds)) (p-2) /\
 e=sizeD (child_size (d::ds)) (p-2) /\ w=newRows (d::ds) (row::ss) r p /\
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x /\
 crossed_rows (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) p f (right_at bare j) c.
Lemma forward_plan n bare j f Q p z e w c :
 let k:=level n in p+3<=reserve_at bare j ->
 measured n (Fb1R (S n)) bare j f Q true p z c ->
 routeAt (upperP k) (atDate k Q) true p z false e w ->
 (power p<=Z.of_nat f)%Z /\ exists dst,c -[tm]->+ dst /\ delivered n bare j Q p e f w dst.
Proof.
 intros k P (Money & R & Eq & F) V.
 destruct (open_plan _ _ _ _ _ _ V) as (d & ds & row & ss & H & H0 & H1 & Z0 & E & W).
 rewrite Z0 in F. unfold atDate in H0.
 destruct (path_stop n _ R Q d ds row ss c H H0 F) as (mid & Path & u & x & C & Stop).
 pose proof (cross_budget _ _ _ P Money) as Paid.
 destruct (rows_cross _ _ _ _ _ _ _ _ _ _ _ H1 Paid Eq Stop) as (s & Run & Rows).
 split;[exact Paid|]. exists s. split;[exact (progress_evstep_trans _ _ _ _ Path Run)|].
 exists d,ds,row,ss,u,x.
 exact (conj H0 (conj H1 (conj E (conj W (conj C Rows))))).
Qed.
End Far.
End lin3e615_cross.

Module lin3e619_top.
Import lin3e582_flow lin3e583_pass lin3e617_path lin3e617_lift lin3e595_calls lin3e614_run lin3e548_count lin3e525_relay lin3e540_touch lin3e578_head
 lin3e549_bounds lin3e221_loop lin3e514_deficit lin3e223_place lin3e550_first lin3e555_age lin3r_rules lin3e619_request lin3e525_bridge lin3e525_depth.
Local Opaque lin3e93_sweep.p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e230_cost.thirdGap firstPrice rootCall upperP atDate ageBase freeAt.
Definition waitingAt n Fb R ds C g j p e v dst :=
 let k:=level n in let Q:=callDate (clockAt ds (S j)-1) in
 exists s w,freeAt n Fb R Q s dst /\ rootCall k (clockAt ds (S j)-1) s /\
    routeAt (upperP k) (atDate k Q) true p s false e w /\
    callers ds (upstairs k) (ageBase k) (List.tl w) C g (S j) v.
Lemma run_prefix n Fb R Q q p z s c :
 roomAt n (Q+q) ->
 routeActions (upperP (level n)) (atDate (level n)) Q q true p z true p s ->
 freeAt n Fb R Q z c ->
 exists dst,c -[tm]->* dst /\ freeAt n Fb R (Q+q) s dst.
Proof.
 intros B T H. destruct q as [|q].
 - destruct T as (_ & _ & ->). rewrite Nat.add_0_r. exists c. exact (conj (evstep_refl _ _) H).
 - destruct (run_flat _ _ _ _ _ _ _ _ _ _ _ B T H) as (dst & P & F).
   exists dst. exact (conj (progress_evstep _ _ _ P) F).
Qed.
Theorem expose_request n Fb R ds C g j t c x p e v :
 let k:=level n in
 6<=k -> firstPrice k x -> clockAt ds (S j)<=x ->
 lin3e617_lift.pending n Fb R ds C g j t c -> due ds (S j) ->
 routeAt C (g j) true p t false e v ->
 exists dst,c -[tm]->* dst /\ waitingAt n Fb R ds C g j p e v dst.
Proof.
 intros k K X L (s & B & T & H) D U.
 destruct (request_lift _ _ _ _ _ _ _ _ T p e v D U)
   as (h & w & A & (q & a & Eq & Path & Step) & Y).
 assert (F:clockAt ds j+q<=x) by lia.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X F B Path) as (z & Run & Call & E).
 rewrite Eq in Call. rewrite <-E in Step.
 pose proof (regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) as J.
 destruct (regular_accept _ _ _ _ _ _ _ _ K Call J Step) as (b & V & _ & Z0 & _).
 pose proof (proj2 (ceiling_count n _ K J)) as Room.
 assert (W:callDate (clockAt ds j)+4*q=callDate h) by (unfold callDate;lia).
 destruct (run_prefix n Fb R (callDate (clockAt ds j)) (4*q) p s z c
    (earlier_room n (callDate (clockAt ds j)+4*q) (S (callDate h)) ltac:(rewrite W;lia) Room) Run H) as (dst & P & S0).
 exists dst. split;[exact P|]. unfold waitingAt.
 replace (clockAt ds (S j)-1) with h by lia.
 exists z,b. rewrite Z0. rewrite W in S0. exact (conj S0 (conj Call (conj V Y))).
Qed.
End lin3e619_top.

Module lin3i10_pay.
Import lin3r_rules lin3e197_span lin3e233_train lin3e366_train lin3k_phi lin3w_wipe lin3e38_lvk lin3e25_body lin3e621_exit lin3e620_ceil lin3e620_drop
 lin3e610_bound lin3e402_band lin3e401_first lin3e213_train lin3e409_rows lin3e116_abs lin3e605_rear lin3e401_scale lin3e402_end lin3e233_mark
 lin3e233_middle lin3e216_room lin3e214_end lin3e93_sweep.
Lemma one_low z p J :
 (10<=p)%nat -> (p+6<=z)%nat -> bres J=1%nat -> (4*J<=3*p4 (S z)+608)%Z ->
 (14*p4 (p+z)<=15*trv p (pairV z p J))%Z.
Proof.
 intros P L M C.
 pose proof (trv_formula p (pairV z p J)) as T.
 unfold pairV,firstV,priceV in *. cbv zeta in *. rewrite M in *. cbn [Nat.eqb] in *.
 pose proof (four_pos p) as P0. pose proof (four_pos z) as Z0.
 pose proof (compare_p4 (p+6) z L) as Cz. rewrite p4plus in Cz. change (p4 6) with 4096%Z in Cz.
 rewrite !fourS in *. rewrite p4plus.
 set (a:=p4 p) in *. set (c:=p4 z) in *.
 set (h:=((-J+3+4*c)/2)%Z) in *.
 assert (H:(c-151<=2*h)%Z) by (unfold h;lia).
 assert (K:(c<=4*(h-(2*(4*(4*a))-2))+4-(2*(4*a)-2)+2)%Z) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) K) as Q.
 assert (X:(a*a*4096<=a*c)%Z) by (pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) Cz);lia).
 clear - C Cz H K P0 Q T X Z0 a c h;nia.
Qed.
Theorem ice_payments u q e b c l a G :
 let z:=sizeD q (e-2) in let r:=snd (lin3h102_rows.iceRear (u-1) z (b mod 4)) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z (u-1) ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 fundedDrop q e b (lin3h84_ice.iceFar (S u)) c l a G ->
 Fin r /\ exists v dst, 1<=v /\ exitBand u z v /\ c -[tm]->+ dst /\ exitForm l v r dst.
Proof.
 intros z r U Scale Size Top (j & Cap & Mid & Before).
 set (p:=u-1) in *.
 replace (S u) with (S (S p)) in Before by (unfold p;lia).
 destruct (lin3h102_exit.ice_exit q e p _ b j l c Scale Size Top Mid Before) as (dst & Path & Out).
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E. cbv zeta in E. fold z in E.
 pose proof (paid_ceiling _ _ _ _ _ Scale Size Cap Top) as D. cbv zeta in D. fold z in D.
 pose proof (cross_top _ _ _ b Scale Mid) as Ct. fold z in Ct.
 pose proof (crossed_residue (e-2) (atOdd q a G) b) as Res.
 destruct (train_band _ _ _ (proj1 Size) E) as (Lo & Hi).
 unfold lin3h102_exit.ice_paid in Out. cbv zeta in Out. fold z in Out.
 set (J:=(valueD (e-2) (atOdd q a G)-Z.of_nat b)%Z) in *.
 set (t:=trv p (pairV z p J)) in *.
 set (y:=p+S z) in *.
 set (B:=j+trainMass (S (S (e-2)))+14+b+trainMass (S (S p))) in *.
 assert (Uy:u+z=y) by (unfold y,p;lia).
 assert (Y:10<=y /\ y<=4*p+1) by (unfold y;destruct Size as (A1 & A2 & A3);lia).
 pose proof (lin3e38_lvk.p4_lin y ltac:(lia)) as Lin. rewrite <-p4_eq in Lin.
 pose proof (lin3e38_lvk.p4_lin p ltac:(destruct Size;lia)) as LinP. rewrite <-p4_eq in LinP.
 pose proof (four_pos y) as Y0. pose proof (four_pos p) as P0.
 unfold r,lin3h102_rows.iceRear. cbv zeta. fold p y.
 unfold exitBand. rewrite Uy.
 destruct (Nat.eqb_spec (b mod 4) 1) as [One|Many];cbn [snd].
 - destruct Out as (X & -> & Price).
   assert (W:weightV J=2%Z) by (unfold weightV;rewrite Res,One;reflexivity).
   rewrite W in Hi.
   pose proof (one_low z p J (proj1 Size) ltac:(destruct Size as (_ & _ & A);exact A)
     ltac:(rewrite Res;exact One) Ct) as Low.
   assert (Py:p4 y=(4*p4 (p+z))%Z) by (unfold y;rewrite Nat.add_succ_r,fourS;reflexivity).
   split;[apply lin3e53_q3.Fin_fzV|].
   destruct X as [|v];[lia|]. exists v. eexists. split;[lia|]. split;[lia|].
   split;[exact Path|]. right. reflexivity.
 - destruct Out as (X & -> & Price).
   pose proof (tail_top z p J (proj1 Size) Ct ltac:(rewrite Res;exact Many)) as T. fold t y in T.
   change (S (2+y)) with (S (S (S y))) in Price. rewrite !fourS in Price.
   split;[apply finite_after|].
   exists (X-2). eexists. split;[lia|]. split;[lia|]. split;[exact Path|].
   left. eexists. split;[reflexivity|].
   replace (X-2+2) with X by lia.
   unfold died,lin3w_wipe.CHr,lin3e197_span.behind.
   replace (S (S y)-1) with (S y) by lia. replace (6*Lp (S y)+2) with (S (S (6*Lp (S y)))) by lia. reflexivity.
Qed.
End lin3i10_pay.

Module lin3i14_e621_exit.
(* the payments of the last visit for either far side: the frozen train by lin3i10_pay, the rest by lin3e621_exit *)
Import lin3r_rules lin3e605_split lin3e476_step lin3e233_mark lin3e366_train lin3e401_scale lin3e233_train lin3e93_sweep lin3e612_all lin3e620_drop
 lin3e25_body lin3e621_exit.
Local Opaque lin3e223_place.bigToken lin3e224_rear.carryData lin3e281_clear.cleared lin3e41_tow.zoneT lin3e525_bridge.freeAt.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem all_payments bare u q e b c l a G :
 let z:=sizeD q (e-2) in let p:=farSize bare u in let r:=snd (exitRear bare u z (b mod 4)) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 fundedDrop q e b (right_at bare u) c l a G ->
 Fin r /\ exists v dst, 1<=v /\ exitBand u z v /\ c -[tm]->+ dst /\ exitForm l v r dst.
Proof.
 destruct ic;[destruct bare|].
 - exact (lin3i10_pay.ice_payments u q e b c l a G).
 - exact (lin3e621_exit.all_payments false u q e b c l a G).
 - exact (lin3e621_exit.all_payments bare u q e b c l a G).
Qed.
End Far.
End lin3i14_e621_exit.

Module lin3e621_rows.
Import lin3r_rules lin3b2_rle lin3e20_asc lin3e20_zone lin3e223_place lin3e233_mark lin3e233_train lin3e257_budget lin3e258_forecast lin3e279_rows
 lin3e280_gap lin3e281_clear lin3e366_train lin3e394_rows lin3e401_scale lin3e41_tow lin3e476_step lin3e529_install lin3e605_split lin3e9_inv
 lin3e9_ret lin3r_round lin3s3_ret lin3e621_exit lin3e620_drop lin3e612_all lin3e422_light lin3e292_price lin3e25_body lin3e230_cost lin3e93_sweep.
Local Opaque thirdGap lin3e276_trail.left_labels lin3e276_enter.measured_child coin forecast bigToken exitForm exitRear.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem restore_paid ds ss r s n l e b bare u c :
 let q:=child_size ds in let h:=sizeD q (e-2) in let rear:=snd (exitRear bare u h (b mod 4)) in
 scales3 q (e-2) -> 64<=u-2 ->
 far_scale h (farSize bare u) ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 light_rows ds ss r ->
 crossed_rows ds ss r s n l e b (right_at bare u) c ->
 Fin rear /\ exists v Bs dst, 1<=v /\ exitBand u h v /\ ge2 Bs /\
 c -[tm]->+ dst /\ exitForm (ls l (btoks Bs)) v rear dst /\
 forall R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l q h rear Scale U Size Top Light T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & Leaf).
   pose proof (proj2 (read_child _ _ _ (Z.to_N (thirdGap (dP d) gf)) _ _ M)) as W.
   unfold light_rows,light in Light. cbn [brief] in Light. rewrite W in Light.
   pose proof (price_drop _ _ _ _ _ _ _ _ _ Scale Light Leaf) as Drop.
   destruct (lin3i14_e621_exit.all_payments bare u (S (Pnx (dP d))) e b c _ _ _ U Scale Size Top Drop)
     as (F & v & dst & Low & Price & Run & Exit).
   split;[exact F|]. exists v,Bs,dst. refine (conj Low (conj Price (conj Y (conj Run (conj Exit _))))).
   intros R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) Scale U Size Top Light T)
     as (F & v & Us & dst & Low & Price & Ge & Run & Exit & A).
   split;[exact F|]. exists v,(Us++Bs),dst. split;[exact Low|]. split;[exact Price|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact Run|]. split.
   + rewrite btoks_app,ls_app3. exact Exit.
   + intros R P. rewrite lin3e9_ret.gapsR_app,(A R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat (v+2)) R) X).
Qed.
End Far.
End lin3e621_rows.

Module lin3e623_resume.
Import lin3r_rules lin3e595_calls lin3e514_deficit lin3e549_bounds lin3e550_first lin3e551_gap lin3e555_age lin3e221_loop lin3e525_bridge
 lin3e525_depth lin3e548_count lin3e614_tower lin3e614_lift lin3e614_run lin3e623_chain lin3e617_lift lin3e617_path lin3e614_seed.
Local Opaque firstPrice resumeAt lin3e578_head.rootCall freeAt ageBase lin3e223_place.upperP lin3e540_touch.atDate duration.
Theorem resume_three n Fb R C g send dep u x z c :
 let k:=level n in let q:=duration dep in
 6<=k -> firstPrice k x -> u+q<=x -> resumeAt k u z ->
 plannedCalls dep C g send (upstairs k) (ageBase k) u (List.tl z) ->
 freeAt n Fb R (launch u) z c ->
 exists ds dst,length ds=S dep /\ due ds 3 /\ c -[tm]->+ dst /\
   lin3e617_lift.pending n Fb R ds C g 1 (merged C (g 0) send) dst.
Proof.
 intros k q K X L Start T H.
 destruct T as (w & ds & Len & E & _ & B3 & W & A).
 destruct (resume_calls k u x q z w K X L Start (A false 0)) as (s & Run & End & Eq).
 pose proof (proj2 (ceiling_count n (callDate (u+q)) K
    (regular_limit k x (callDate (u+q)) K X ltac:(unfold callDate;lia)))) as B.
 assert (J:launch u+(3+4*q)=callDate (u+q)) by (unfold launch,callDate;lia).
 assert (Less:launch u+(3+4*q)<=S (callDate (u+q))) by lia.
 destruct (run_flat n Fb R (launch u) (2+4*q) false 0 z false s c
    (earlier_room n _ _ Less B) Run H) as (dst & P & F).
 change (freeAt n Fb R (launch u+(3+4*q)) s dst) in F. rewrite J in F.
 exists ds,dst. refine (conj Len (conj B3 (conj P _))).
 exists s. rewrite E. split;[exact End|]. split;[rewrite Eq;exact W|exact F].
Qed.
End lin3e623_resume.

Module lin3e623_stop.
Import lin3r_rules lin3e221_loop lin3e91_chain lin3e619_top lin3e549_bounds lin3e41_tow lin3e514_deficit lin3e540_touch lin3e555_age lin3e223_place
 lin3e526_join lin3e582_step lin3e582_path lin3e615_cross lin3e529_join lin3e279_rows lin3e366_train lin3e233_mark lin3e617_path lin3e525_bridge
 lin3e582_flow lin3e227_relay.
Local Opaque lin3e93_sweep.p4 newRows clockAt dP.
Lemma relay_date k Q : atDate k Q=balanceAt k (20+8*Q) (3+2*Q).
Proof. reflexivity. Qed.
End lin3e623_stop.

Module lin3e626_cross.
Import lin3r_rules lin3e605_split lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch lin3e233_mark lin3e366_train lin3e224_rear lin3e394_rows
 lin3e526_path lin3e91_chain lin3e401_scale lin3e233_train lin3e582_path lin3e525_relay lin3e525_bridge lin3e529_room lin3e279_rows lin3b2_rle
 lin3e610_shift lin3e13_turn lin3r_round lin3e615_edit lin3e529_join lin3e621_rows lin3e621_exit lin3e626_kind lin3e422_light lin3e93_sweep.
Local Opaque bigToken carryData lin3e281_clear.cleared lin3e41_tow.zoneT freeAt lin3e612_all.exitRear atDate level lin3e584_plan.altitude
 lin3e597_height.contactHeight.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem cross_closed n bare j Q p b c d ds row ss u x :
 let k:=level n in let r:=atDate k Q in
 let e:=sizeD (child_size (d::ds)) (p-2) in let Rt:=right_at bare j in
 let w:=newRows (d::ds) (row::ss) r p in
 light_rows (d::ds) (row::ss) r ->
 roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (Z.of_nat b<=p4 (z3 (child_size (d::ds)) (p-2)))%Z ->
 shortPath d ds row ss r -> scales3 (child_size (d::ds)) (p-2) ->
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x ->
 crossed_rows (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) p b Rt c ->
 exists R v last,suffix (nextKind (Swept bare) (b mod 4)) (nextSize (Swept bare) j e (b mod 4))=den R 0inf /\
 payBand j e v /\ c -[tm]->+ last /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows v w) last.
Proof.
 intros k r e Rt w Light Room Min Size Top Short Scale Carry Rows.
 destruct (restore_paid _ _ _ _ _ _ _ _ bare j c Scale Min Size Top Light Rows)
   as ((R & F) & v & Bs & dst & Low & Price & Ge & Run & Exit & Gap).
 specialize (Gap R (upperP k)). rewrite <-F in Gap.
 rewrite <-swept_transition. assert (B:payBand j e v) by (unfold payBand;unfold exitBand in Price;fold e in Price;lia).
 exists R,v. unfold w,newRows. rewrite (change_token _ _ _ _ _ _ _ Short).
 destruct Exit as [(tail & Eq & D)|D].
 - rewrite Eq in Gap. replace v with (v+2-2) in Gap at 1 by lia.
   destruct (shift_room n (Fb1R (S n)) Q u x Bs (v+2) tail R _
     Room Carry Ge ltac:(lia) Gap) as (last & Path & A).
   rewrite D in Run. exists last. exact (conj F (conj B (conj (progress_trans _ _ _ _ Run Path) A))).
 - rewrite <- (lin3e13_turn.rs_tl0_rep v _) in Gap.
   destruct (shift_room_word n (Fb1R (S n)) Q u x Bs (repeat Tp (S v)) _ R _
      Room Carry Ge eq_refl Gap) as (last & Path & A).
   rewrite D in Run. exists last. exact (conj F (conj B (conj (progress_trans _ _ _ _ Run Path) A))).
Qed.
End Far.
End lin3e626_cross.

Module lin3e628_direct.
Import List lin3e626_direct lin3e277_rows lin3e279_rows lin3e280_gap lin3e293_unwind lin3e422_light lin3e426_rows lin3e625_rows lin3e626_kind
 lin3e626_leaf lin3e77_real lin3e628_ratio lin3r_rules lin3b2_rle lin3m2_ahalf lin3e9_ret lin3e20_asc lin3e223_place lin3e93_sweep.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem wide_direct_closed s p ds ss r t n l Rt c :
 let q:=child_size ds in let rho:=bres (leafReading ds ss r) in
 stableSize s p q -> suffix s p=den Rt 0inf ->
 light_rows ds ss r -> stopped_rows ds ss r t n l Rt c ->
 exists R R0 Bs b a, suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 payBand p q (N.to_nat (a-2)) /\ (2<=a)%N /\ ge2 Bs /\ (2<=b)%N /\
 c -[tm]->+ Walk l Bs b R0 /\
 gapsR Bs ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (bigToken t n-2)) *> den (rebuild ds ss r a R) 0inf.
Proof.
 intros q rho G E L T. apply (direct_closed s p ds ss r t n l Rt c);[|exact E|exact L|exact T].
 fold q. unfold stableSize in G. unfold directGuard,lin3e233_mark.scales3,lin3e292_room.separation.
 destruct s;cbn [slack] in G;lia.
Qed.
End Far.
End lin3e628_direct.

Module lin3e628_close.
Import List lin3e626_close lin3e233_mark lin3e233_train lin3e277_rows lin3e279_rows lin3e366_train lin3e394_rows lin3e401_scale lin3e605_split
 lin3e626_kind lin3e221_loop lin3e224_rear lin3e422_light lin3e525_relay lin3e526_path lin3e529_join lin3e540_touch lin3e582_path lin3e625_shift
 lin3e626_cross lin3e626_leaf lin3e91_chain lin3e628_ratio lin3e628_direct lin3b2_rle lin3e93_sweep.
Section Far. Context {ic:lin3e476_step.Far}.
Definition wide_farHit s p e b ds ss r u x l c :=
 let q:=child_size ds in
 match s with
 | Swept one =>
   scales3 q (e-2) /\ 64<=p-2 /\ far_scale (sizeD q (e-2)) (farSize one p) /\
   (Z.of_nat b<=p4 (z3 q (e-2)))%Z /\ crossed_rows ds ss r u x l e b (suffix s p) c
 | _ => stableSize s p q /\ exists Rt,suffix s p=den Rt 0inf /\ stopped_rows ds ss r u x l Rt c
 end.
Lemma wide_direct_shift n Q d ds row ss u x s p e Rt c :
 let k:=level n in let r:=atDate k Q in let q:=child_size (d::ds) in
 let rho:=bres (leafReading (d::ds) (row::ss) r) in
 let z:=newRows (d::ds) (row::ss) r e in
 roomAt n Q -> shortPath d ds row ss r -> light_rows (d::ds) (row::ss) r ->
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x ->
 stableSize s p q -> suffix s p=den Rt 0inf ->
 stopped_rows (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) Rt c ->
 farReturn n Q s p q rho z c.
Proof.
 intros k r q rho z Room Short Light Carry G E T.
 destruct (wide_direct_closed s p _ _ _ _ _ _ _ _ G E Light T)
    as (R & R0 & Bs & b & a & Tail & Band & Low & Ge & Min & Run & Gap).
 destruct (shift_again n Q R u x R0 Bs b c d ds row ss r e a Room Carry Short Low Ge Min Run Gap)
    as (dst & P & End).
 exists R,(N.to_nat (a-2)),dst. exact (conj Tail (conj Band (conj P End))).
Qed.
Theorem wide_far_closed n Q s p e b d ds row ss u x c :
 let k:=level n in let r:=atDate k Q in
 let q:=contactScale s (child_size (d::ds)) e in
 let rho:=contactDigit s b (d::ds) (row::ss) r in
 let z:=newRows (d::ds) (row::ss) r e in
 roomAt n Q -> shortPath d ds row ss r -> light_rows (d::ds) (row::ss) r ->
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x ->
 wide_farHit s p e b (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) c ->
 farReturn n Q s p q rho z c.
Proof.
 intros k r q rho z Room Short Light Carry H. destruct s.
 1: { destruct H as (A & B & C & D & T).
   exact (cross_closed n one p Q e b c d ds row ss u x Light Room B C D Short A Carry T). }
 all: destruct H as (G & Rt & E & T);
    exact (wide_direct_shift n Q d ds row ss u x _ p e Rt c Room Short Light Carry G E T).
Qed.
End Far.
End lin3e628_close.

Module lin3e633_odd.
Import List lin3e221_loop lin3e279_rows lin3e422_light lin3e526_path lin3e529_join lin3e540_touch lin3e582_path lin3e626_close lin3e91_chain
 lin3e628_ratio lin3e628_close lin3r_rules lin3c3_marker lin3e223_place lin3e626_kind lin3e525_bridge lin3e623_stop lin3e582_step lin3e41_tow
 lin3e233_train lin3e366_train lin3b2_rle lin3e525_relay lin3e394_rows lin3e359_return lin3e203_ret lin3e401_scale lin3e605_split lin3e233_mark
 lin3e93_sweep.
Local Opaque child_size atDate freeAt newRows stableSize.
Section Far. Context {ic:lin3e476_step.Far}.
Definition shortInput s p q e b R :=
 match s with
 | Swept one =>
   scales3 q (e-2) /\ 64<=p-2 /\ far_scale (sizeD q (e-2)) (farSize one p) /\
   (power e<=Z.of_nat b<=p4 (z3 q (e-2)))%Z /\
   mk6 *> trainE e b (suffix s p)=den R 0inf
 | _ => stableSize s p q /\ suffix s p=den R 0inf
 end.
Lemma odd_entry n Q s p e b d ds row ss R c :
 let k:=level n in let r:=atDate k Q in let q:=child_size (d::ds) in
 let z:=newRows (d::ds) (row::ss) r e in
 roomAt n Q -> dP d=upperP k -> shortPath d ds row ss r ->
 light_rows (d::ds) (row::ss) r -> shortInput s p q e b R ->
 freeAt n (Fb1R (S n)) R Q (zoneT (d::ds) (row::ss) []) c ->
 farReturn n Q s p (contactScale s q e) (contactDigit s b (d::ds) (row::ss) r) z c.
Proof.
 intros k r q z Room E T L H F. unfold r in T. pose proof T as S0. rewrite relay_date in S0.
 destruct (path_stop n _ R Q d ds row ss c E S0 F) as (mid & Run & u & x & C & A).
 rewrite <-relay_date in A.
 assert (J:exists a,c -[tm]->+ a /\
   wide_farHit s p e b (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) a).
 { destruct s.
   - destruct H as (Scale & Min & Far & [G U] & Eq).
     destruct (rows_cross _ _ _ _ _ _ _ _ _ _ _ Scale G Eq A) as (y & P & Y).
     exists y. exact (conj (progress_evstep_trans _ _ _ _ Run P)
       (conj Scale (conj Min (conj Far (conj U Y))))).
   - exists mid. exact (conj Run (conj (proj1 H) (ex_intro _ R (conj (proj2 H) A)))).
   - exists mid. exact (conj Run (conj (proj1 H) (ex_intro _ R (conj (proj2 H) A)))).
   - exists mid. exact (conj Run (conj (proj1 H) (ex_intro _ R (conj (proj2 H) A)))). }
 destruct J as (y & Path & Hit).
 destruct (wide_far_closed n Q s p e b d ds row ss u x y Room T L C Hit)
   as (Rt & v & dst & Tail & B & Move & Free).
 exists Rt,v,dst. exact (conj Tail (conj B (conj (progress_trans _ _ _ _ Path Move) Free))).
Qed.
End Far.
End lin3e633_odd.

(* 17 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial d31_to_e16_pi
 d40_to_r20_jumpc d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e115_to_e362_gate e12_to_e17_bval
 e17_to_e19_step e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e20_to_ex5_tie e213_to_e220_choice e213_to_e221_partial e229_to_e233_mark
 e229_to_e302_slope e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e26_to_e485_digits e27_to_e28_merge e27_to_e38_up
 e27_to_xv8_fall e308_factor_to_test e30_to_e40_chk e33_to_e115_p10 e343_to_e695_law e35_to_e36_word e36_to_e78_old e38_to_e772_index
 e39_to_e365_tight e39_to_w08_pow e40_to_e108_tow e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e503_to_e538_tests e650_to_xv4_visit
 e713_to_e722_cap e714_to_x04_gap e732_to_v12_mid e74_to_e196_spill e774_to_e775_short e774_to_xu8_good e775_law_to_law e775_to_w45_switch
 e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range f14_to_v04_gain f15_to_w59_price m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e775_walk.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3m2_ahalf lin3s3_ret lin3r13_psi lin3r19_jump lin3e9_inv lin3e17_ret
 lin3e20_asc lin3e17_law lin3e775_bill lin3e775_finish lin3e774_residue.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR.
Definition shortE q n T := evenValue q n true (T+scale (S q)).
Definition shortCost q n T :=
 let P:=(q+n+3)%nat in
 shortE q n T-4*Z.of_nat P-8-psi (FE P tE) 0+Z.of_nat (cOv P).
Definition shortToken q n T :=
 shortE q n T+Z.of_N (qK (n-1))-T-2*Z.of_nat q+10+2*Z.of_nat (q+n+3).
Lemma short_walk q n T v i m g Bs l R :
 bill q n T true (T+scale (S q)) i m -> (4100<=g)%N ->
 6<=v -> shortCost q n T<=Z.of_N g-4 ->
 5<=shortToken q n T /\
 post q n v i m g (ls l (btoks Bs)) (den R 0inf) -[tm]->+
 Walk l (Z.to_N v::Bs) (Z.to_N (shortToken q n T))
 (sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q n T))::R).
Proof.
 intros (I & C & F) Hg V Room.
 set (P:=(q+n+3)%nat) in *. fold (shortE q n T) in C,F.
 assert (B:shortToken q n T=Z.of_N (5+3*i+m)).
 { unfold shortToken. fold P. lia. }
 split;[lia|]. rewrite B,N2Z.id.
 pose proof (used_psi (FE P tE) i i (or_introl eq_refl)
   ltac:(change (maxSN (FE P tE)) with (LpN P-1)%N;lia) ltac:(lia)) as U.
 rewrite N.sub_diag in U.
 assert (Eq:shortCost q n T=Z.of_N (usedFN (FE P tE) i i)+Z.of_nat (cOv P)).
 { unfold shortCost. fold P. lia. }
 pose proof (phiFN_eq (FE P tE) (N.to_nat i)) as EF. rewrite N2Nat.id in EF.
 pose proof (usedFN_eq (FE P tE) (N.to_nat i) (N.to_nat i)) as EU. rewrite N2Nat.id in EU.
 assert (I0:(N.to_nat i<Lp P)%nat) by (rewrite LpN_eq in I;lia).
 set (r:=Z.to_N (Z.of_N g-4-shortCost q n T)).
 pose proof (bc_ovf_x P (N.to_nat i) l (btoks (Z.to_N v::Bs)) (N.to_nat m) (N.to_nat r) (den R 0inf) I0) as Run.
 replace (usedF (FE P tE) (N.to_nat i) (N.to_nat i)+cOv P+N.to_nat r)%nat
     with (N.to_nat (g-4)) in Run by (unfold r;lia).
 unfold post. fold P. rewrite EF. cbn [phiF fst].
 replace (ls (ls l (btoks Bs)) [2%nat;Z.to_nat v]) with (ls l (btoks (Z.to_N v::Bs))).
 2:{ change (btoks (Z.to_N v::Bs)) with ([2%nat;N.to_nat (Z.to_N v)]++btoks Bs).
     rewrite ls_app3. replace (N.to_nat (Z.to_N v)) with (Z.to_nat v) by lia. reflexivity. }
 eapply progress_evstep_trans;[exact Run|].
 unfold Walk,lin3w_wipe.CHr. rewrite sRuns_den,lin3d40_bridge.den_cons1.
 rewrite <- (app_nil_r (repeat Tp _)),rs_repP. cbn [rs].
 replace (N.to_nat (5+3*i+m)) with (S (S (3+(3*N.to_nat i+N.to_nat m)))) by lia.
 apply evstep_refl.
Qed.
End lin3e775_walk.

Module lin3e775_budget.
Import lin3m2_ahalf lin3r13_psi lin3e9_inv lin3e775_bill lin3e774_residue lin3e775_walk lin3e230_tight lin3e35_cst lin3e35_kap lin3e35_hcr lin3e38_sz
 lin3e227_upper lin3e288_reserve lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR.
Lemma small_cost p q n T i m :
 (q+n=2*p)%nat -> bill q n T true (T+scale (S q)) i m ->
 shortCost q n T<=256*scale p*scale p+18*Z.of_nat p+40.
Proof.
 intros J (I & _ & V). fold (shortE q n T) in V. unfold shortCost. cbv zeta.
 replace (q+n+3)%nat with (S (q+n+2)) in * by lia.
 pose proof (pow4_L (S (q+n+2))) as L. fold (scale (S (S (q+n+2)))) in L.
 replace (S (S (q+n+2))) with (4+(p+p))%nat in L by lia.
 rewrite !scale_add in L. change (scale 4) with 256 in L.
 rewrite psiE_gen. pose proof (kapG_le 1 (q+n+2)). pose proof (proj1 (cOv_spec (S (q+n+2)))).
 unfold psi in V. nia.
Qed.
End lin3e775_budget.

Module lin3e776_enough.
Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e27_merge lin3e774_residue lin3e38_lvk lin3e271_full lin3e230_tight lin3e35_kap lin3e35_hcr lin3e38_sz
 lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition enoughSlot P g :=
 256*scale P*scale P+18*Z.of_nat P+40+4100<=Z.of_N g.
Local Opaque OGc LpN.
Lemma enough_math X n l u b c :
 976<=n -> n<=l -> 4*X=3*l+1 ->
 4096*(X*X)-5000*X<=15*u -> 0<=b -> 0<=c ->
 256*X*X+18*n+40+4100<=Z.of_N (Z.to_N
   (Z.of_N (Z.to_N ((128*X+1)*b+u))-4+4*c-(24*l-9*n-4)-(6*l-6+(2*l-3*n+2)))).
Proof.
 intros. pose proof (no_loss ((128*X+1)*b+u)).
 match goal with |- _<=Z.of_N (Z.to_N ?A) => pose proof (no_loss A) end.
 assert (G:0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;lia).
 assert (J:700*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (256*X*X) with (256*(X*X)) by ring. lia.
Qed.
Lemma fee_enough P b c : RegSz P -> 0<=b -> 0<=c ->
 enoughSlot P (train_cost P b c).
Proof.
 intros R B C. pose proof (OG_R P R) as F. fold (scale P) in F.
 pose proof (pow4_L P) as E. fold (scale (S P)) in E. rewrite scaleS in E.
 pose proof (LpN_lin P). pose proof (proj1 R).
 unfold enoughSlot,train_cost,gz,tollL. cbv zeta.
 rewrite (KR_R P R),(UoN_R P R),(KdC_R P R).
 fold (scale P).
 pose proof (enough_math (scale P) (Z.of_nat P) (Z.of_N (LpN P)) (OGc (S P) (KR P) true) b c ltac:(lia) ltac:(lia) E F B C) as Z. rewrite (KR_R P R) in Z. exact Z.
Qed.
End lin3e776_enough.

Module lin3v02_merge.
Import lin3e51_wake lin3e213_contact lin3e213_train lin3e216_room lin3e220_boundary lin3e220_branches lin3e220_merge lin3e221_loop lin3r_rules
 lin3r_round lin3b2_rle lin3d25_train lin3m2_ahalf lin3e9_inv lin3e20_zone lin3e712_rest lin3b1_jump lin3e37_lean lin3e108_l1s lin3e137_cnt
 lin3e212_merge lin3e213_pair lin3e221_place lin3e220_choice lin3e221_full lin3e223_token lin3e223_place lin3e221_blocks lin3e308_gate lin3e308_test
 lin3e326_convert lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e448_cross lin3e700_space lin3e787_after
 lin3e96_ind lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail lin3f01_enter lin3e93_sweep lin3e450_end lin3e450_trail lin3f01_site.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex tailAt
 headFits.
Definition fullMerge ka i t :=
 forall l w r, 4100<=w -> exists rho m,
  (rho<LpN (sizeM ka))%N /\
  Z.of_N (demand (PK ka) rho)=billM ka i (2+t) /\
  (3*Z.of_N rho+Z.of_N m+3=gainM ka i (2+t))%Z /\
  (billM ka i (2+t)<4*p4 (sizeM ka))%Z /\
  before_merge ka i t w l r -[tm]->+ mergedM ka l (blocks ka i t) w r rho m.
Theorem full_choice ka i j rho m w l Xs p r :
 (rho<LpN (sizeM ka))%N -> Z.of_N (demand (PK ka) rho)=billM ka i j ->
 (3*Z.of_N rho+Z.of_N m+3=gainM ka i j)%Z -> 4<=w ->
 let q:=sizeM ka in let d:=signedM ka i j w in let B:=massM ka rho m w in
 let X:=ls l (btoks Xs) in let c:=endAt q p d B X r in
 mergedM ka l Xs w (trainR (dts p) r) rho m -[tm]->* c /\
 ((billM ka i j+4<=Z.of_nat w)%Z <-> atJ q d=0%N) /\
 ((d+Z.of_nat (cOv q)<=0)%Z ->
    Z.of_nat (residueM ka i j w)=(-d-Z.of_nat (cOv q))%Z /\
    c -[tm]->+ released q p d (countM ka i j) l Xs r).
Proof.
 intros I D G W q d B X c.
 assert (J:(rho<=maxSN (evenF q))%N) by (change (rho<=LpN (sizeM ka)-1)%N;lia).
 assert (E:debt q rho (w-4)=d).
 { unfold debt,d,signedM,q,evenF,sizeM,demand in *. lia. }
 pose proof (signed_contact q rho (N.to_nat m) (w-4) p X r J) as P.
 cbv zeta in P. rewrite E in P. fold B in P. destruct P as (U & H).
 split;[exact U|].
 destruct (select_contact _ _ _ _ _ _ _ H) as (A & A0 & _).
 split;[unfold d,signedM in *;lia|].
 intro Z0. pose proof (full_pair q p d B l Xs r c H Z0) as V.
 cbv zeta in V. replace (B-(cellsFN (evenF q) 0+Z.to_nat (-d))) with (countM ka i j) in V.
 - exact V.
 - unfold B,massM. fold q. rewrite (count_zero _ _ _ _ _ J E ltac:(lia)).
   unfold countM. lia.
Qed.
Theorem full_overflow ka i t w l r :
 let q:=sizeM ka in let j:=2+t in let z:=upperP ka in
 3<=ka -> fullMerge ka i t -> arrival_data ka i t ->
 (2*p4 z<=Z.of_nat w)%Z ->
 atJ q (signedM ka i j w)=0%N /\
 (p4 z<=Z.of_nat (residueM ka i j w))%Z /\
 sufficient ka (countM ka i j) /\
 before_merge ka i t w l r -[tm]->+ after_wide ka i t w l r.
Proof.
 intros q j z K F (Y & _) W.
 assert (N0:5<=q) by (unfold q,sizeM,PEof,PK;lia).
 assert (Z0:S (S q)<=z) by (unfold z;rewrite (proj1 (sizes_upper ka));unfold q in *;lia).
 pose proof (compare_p4 6 z ltac:(lia)) as L. change (4096<=p4 z)%Z in L.
 pose proof (compare_p4 (S (S q)) z Z0) as L2. rewrite !fourS in L2.
 assert (W0:4100<=w) by (clear -L W;lia).
 destruct (F l w r W0) as (rho & m & I & D & G & Hi & R).
 pose proof (proj1 (cOv_spec (sizeM ka))) as Cv. fold q in Cv,Hi.
 assert (A:(signedM ka i j w+Z.of_nat (cOv q)<= -p4 z)%Z).
 { unfold signedM. fold j. unfold j. lia. }
 destruct (full_choice ka i j rho m w l (blocks ka i t) 0 r I D G ltac:(lia))
   as (Q & Zero & T).
 destruct (T ltac:(unfold q in A;clear -A L;lia)) as [B X].
 split;[apply Zero;unfold signedM in A;(clear - A L Zero j q z;lia)|]. split;[fold q in B;lia|].
 split;[exact (carry_funds ka i j K Y)|].
 exact (progress_trans _ _ _ _ R (evstep_progress_trans _ _ _ _ Q X)).
Qed.
Theorem full_truncated ka nn a i t w l R :
 3<=ka -> fitsK ka nn -> 4<=a<=nn -> i=i0K ka+(a-2) -> 1<=t ->
 valOKh ka i (2+t) -> enables ka i t -> fullMerge ka i t ->
 arrival_data ka i t -> (2*p4 (upperP ka)<=Z.of_nat w)%Z ->
 let g:=N.of_nat (countM ka i (2+t)+3) in
 (L6K ka<=g)%N /\ (p4 (upperP ka)<=Z.of_nat (residueM ka i (2+t) w))%Z /\
 exists Rt, frozenM ka i t w (den R 0inf)=den Rt 0inf /\
 before_merge ka i t w l (den R 0inf) -[tm]->+ after_wide ka i t w l (den R 0inf) /\
 TrL ka a t g [] Rt l (after_wide ka i t w l (den R 0inf)).
Proof.
 intros K F A I T V E B D W g.
 destruct (full_overflow ka i t w l (den R 0inf) K B D W) as (_ & Pay & S & P).
 destruct (wide_change ka nn a i t w l R K F A I T V E S) as (Rt & H & End).
 split;[exact (ample_trail _ _ K S)|]. split;[exact Pay|].
 exists Rt. exact (conj H (conj P End)).
Qed.
Theorem tail_merge_full n q rear c :
 let ka:=level n in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 fullMerge ka (j+2) (S d) -> pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear MergeTwo dst.
Proof.
 intros ka j0 d0 Room Test Guard (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After |- *.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test.
 destruct Test as (_ & Two & NoPay).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 destruct After as (Data & ->).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 2 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+2) with (S (S k)) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S (S k))) in *.
 assert (Ej:j+2=i0K ka+(a-2)) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 assert (V2:valOKh ka (j+2) (2+S d)) by (apply V;lia).
 assert (Ex:expOK (j+2) (2+S d)) by (exact (valOKh_exp ka K _ _ V2)).
 destruct (full_truncated ka (pairBase ka false k+10) a (j+2) (S d) w
    (restAt ka false (cntA (S n) false) (S (S k)) l) O K F ltac:(lia) Ej ltac:(lia)
    V2 Two Guard Data Bound) as (Pay & _ & Rt & H & Path & Start).
 assert (P160:(2^pK ka<=160*Yq ka (j+2) (2+S d))%Z).
 { pose proof (proj2 (merge_amount ka (j+2) (S d) K V2)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq ka (j+2) (2+S d)) (2^pK ka)) as [L|L];[exfalso;exact (NoPay (M L))|exact L]. }
 rewrite Ej in Ex,P160.
 pose proof (head_slack n (S (S k)) a (S d) A4 ltac:(lia) X ltac:(lia) Ex P160) as Fits.
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S d))%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(clear;lia) ltac:(unfold pK;(clear - ka;lia))). clear - A4 H0 P160 a d ka;lia. }
 destruct (finish_cross n l (S (S k)) a (S d) _ Rt _ A4 ltac:(clear - d;lia) X ltac:(clear - Count k;lia) Ex Price Fits Pay Start)
   as (dst & Run & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exists (S (S k)),a,(S d). eexists. exists Rt. split;[|exact (conj Pay End)].
 split;[reflexivity|]. exists s,m. split;[exact C|]. cbv zeta.
 repeat split;try reflexivity. symmetry. exact H.
Qed.
End lin3v02_merge.

Module lin3v04_base.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r13_psi lin3r19_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_val
 lin3e20_asc lin3e20_zone lin3e27_merge lin3e525_tick lin3e17_law lin3e774_residue lin3e28_merge lin3e772_res lin3e774_clock lin3e772_index
 lin3e767_cross lin3e38_sz lin3e35_kap lin3v04_land lin3e35_wok lin3e35_mwin lin3e102_model lin3e104_cst lin3e212_merge lin3e213_pair lin3e220_merge
 lin3e221_blocks lin3e92_inv lin3e448_cross lin3e701_range lin3v04_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation fullMerge := lin3v02_merge.fullMerge.
Local Opaque KR lin3e570_row.rowIn.
Theorem base_seed ka x b :
 let P:=PK ka in let h:=hK ka in let T:=b*scale P-chargeAt P x in
 (3<=ka)%nat -> x mod mZ h=clK ka ->
 digits P h T /\ (0<=T -> goodE P h T).
Proof.
 intros P h T K R.
 pose proof (h_bd ka K) as Hh. fold h in Hh.
 pose proof (P_l ka K) as PL. fold P in PL. unfold lK in PL.
 pose proof (LpN_lin (ka-1)) as Hl.
 assert (Size:(3*h+4<=P)%nat) by lia.
 set (M:=scale (S (S h))). set (A:=chargeAt P (clK ka)).
 destruct (scale_div (S (S h)) P ltac:(lia)) as [v V]. fold M in V.
 assert (W:mwin true P (ka+4) h (Z.to_N (A mod M))=true) by exact (mwin_K ka K).
 assert (F:forall bb,bb*scale P-chargeAt P x= -A+(bb*v-x/mZ h)*M).
 { intro bb. pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as U.
   rewrite R in U. unfold A,chargeAt. rewrite V.
   assert (M4:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
   rewrite M4. (clear - A Hh Hl K M M4 P PL R Size U h; nia). }
 assert (D:digits P h T).
 { split;[exact Size|].
   pose proof (dm_K ka K) as DM. fold P h in DM.
   change (Z.to_N (A mod M)=(4^N.of_nat (S (S h))-Tv (Wd (Nat.odd ka) [pB;pC;pA] (Nat.div2 ka)))%N) in DM.
   pose proof (Exv ka K) as EX. pose proof (EM ka K) as EMv. fold h in EMv.
   pose proof (v_ge ka K) as Hv. pose proof (u_v ka K) as Eu.
   pose proof (lK_4 ka ltac:((clear - K; lia))) as El. unfold lK in El.
   pose proof (h_m ka K) as Eh. fold h in Eh.
   pose proof (powv ka K 5%nat) as E5. rewrite <-Eh in E5. change (4^N.of_nat 5)%N with 1024%N in E5.
   set (xm:=Tv (Wd (Nat.odd ka) [pB;pC;pA] (Nat.div2 ka))) in *.
   set (v2:=(4^N.of_nat (2*Nat.div2 ka))%N) in *.
   assert (MN:M=Z.of_N (4^N.of_nat (S (S h)))) by (unfold M,scale;rewrite p4_NZ;reflexivity).
   assert (HN:scale h=Z.of_N (4^N.of_nat h)) by (unfold scale;rewrite p4_NZ;reflexivity).
   pose proof (scale_pos (S (S h))) as L. fold M in L.
   pose proof (Z.mod_pos_bound A M L) as Bd.
   pose proof (Z.div_mod A M ltac:((clear - A Bd L M; lia))) as Dv.
   assert (Dz:A mod M=M-Z.of_N xm).
   { apply (f_equal Z.of_N) in DM. rewrite Z2N.id in DM by (clear - A Bd L M; lia).
     rewrite DM,N2Z.inj_sub by (clear -EX EMv Hv;destruct (Nat.odd ka);lia). rewrite <-MN. reflexivity. }
   exists (Z.of_N xm),(b*v-x/mZ h-A/M-1).
   split.
   - unfold T. rewrite (F b). rewrite Dz in Dv.
     assert (Eq: -A=Z.of_N xm-(A/M+1)*M) by (clear -Dv;lia).
     rewrite Eq. change (scale (S (S h))) with M. ring.
   - unfold marginSize. change (scale (S (S h))) with M. rewrite MN,HN,EMv,E5.
     clear -EX Hv Eu El PL. destruct (Nat.odd ka);(clear - EX El Eu Hv P PL v2 xm; lia). }
 split;[exact D|]. intro X. split;[exact D|]. split;[exact X|].
 destruct (from_windowE P (ka+4) h A T W ltac:(lia) X (ex_intro _ _ (F b))) as [S1 En].
 split;[exact S1|]. split;[|exact En].
 apply (from_windowE P (ka+4) h A _ W ltac:(lia));[pose proof (scale_pos (S (S P)));(clear - A H K M P T X h; lia)|].
 exists (b*v-x/mZ h+16*v). unfold T. rewrite (F b),(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
Lemma bill_ceiling n (HS:SzOK n) r :
 15*(12*Z.of_nat n+16+4*r)<=352*4^Z.of_nat n ->
 128 * 4 ^ Z.of_nat n * r + PEc (S n) (KR n) true - psi (FE (PEof n) tE) 0 <
 4 * 4 ^ Z.of_nat (PEof n).
Proof.
 intro H0. pose proof (proj1 HS) as HR. pose proof (proj1 HR) as Hn.
 replace (PEof n) with (2*S n+2)%nat by (unfold PEof;lia).
 rewrite <- (mPE_R n HS), <- (mpsiE0_R n HS). unfold mPE,mpsiE0.
 rewrite (mcK_R n HS). set (p:=Z.of_nat n) in *.
 pose proof (cK_closed n) as EcK. pose proof (L_A n HR) as EL.
 pose proof (n_A n HR) as EN. pose proof (A_big n HR) as EB.
 assert (E1: 4 ^ Z.of_nat (2*S n+2) = 256 * (4 ^ p * 4 ^ p)).
 { replace (Z.of_nat (2*S n+2)) with (p+p+4) by (unfold p;lia).
   rewrite !Z.pow_add_r by (unfold p;lia). change (4^4) with 256. ring. }
  assert (E2 : 4 * 4 ^ (2 * p - 1) = 4 ^ p * 4 ^ p).
  { replace (4 ^ p * 4 ^ p) with (4 ^ (2 * p - 1 + 1)) by (rewrite <- Z.pow_add_r by (unfold p;lia); f_equal; unfold p;lia).
    rewrite Z.pow_add_r by (unfold p;lia). change (4 ^ 1) with 4. ring. }
  assert (E3 : 16 ^ Z.of_nat (S n) = 16 * (4 ^ p * 4 ^ p)).
  { change 16 with (4 ^ 2) at 1. rewrite <- Z.pow_mul_r by (unfold p;lia). replace (2 * Z.of_nat (S n)) with (p + p + 2) by (unfold p;lia).
    rewrite !Z.pow_add_r by (unfold p;lia). change (4 ^ 2) with 16. ring. }
  assert (E4 : 4 ^ Z.of_nat (S n) = 4 * 4 ^ p) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by (unfold p;(clear - Hn;lia)); reflexivity).
  rewrite E1. rewrite E3, E4 in EcK.
  assert (EKC : mK p + mCw p = 12 * Z.of_N (LpN n) - 12 * p - 20) by (unfold mK, mCw,p; rewrite mL_L; ring).
  rewrite EKC.
 fold p in EL,EN,EB,EcK,H0.
 revert EcK EL EN EB H0 E2. generalize (cK n) (Z.of_N (LpN n)) (4^(2*p-1)) (4^p). clearbody p.
 clear. intros cK L b a EcK EL EN EB H0 E2.
 assert (H1:15*(12*p+16+4*r)<=352*a-1) by lia.
 assert (H2:a*(15*(12*p+16+4*r))<=a*(352*a-1)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:a*(3*L)=a*(4*a-1)) by (rewrite EL;reflexivity).
 lia.
Qed.
Lemma base_contact ka i t :
 let P:=PK ka in let x:=remT ka i (2+t) in
 (3<=ka)%nat -> arrival_data ka i t ->
 contactData P x (sixGap P-4)%N (exS P (Z.to_N x)) (exN P (Z.to_N x)).
Proof.
 intros P x K (Y & S1 & U & D). fold P x in Y,S1,U,D.
 pose proof (ample P (regP ka K)) as Am. unfold sixGap in *. rewrite lin3e0_fastphi.LpF_eq in *.
 split;[exact S1|]. split;[lia|]. split;[lia|exact U].
Qed.
Theorem base_merge ka i t :
 (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 15*deficit ka i (2+t)<=352*4^Z.of_nat (PK ka) -> fullMerge ka i t.
Proof.
 intros K V Data Max l w r W.
 pose proof (base_contact ka i t K Data) as C. cbv zeta in C.
 pose proof (remT_resH ka K i (2+t) ltac:(lia) V) as Mod.
 destruct Data as (Y & S1 & U & D).
 set (P:=PK ka) in *. set (x:=remT ka i (2+t)) in *.
 set (a:=exS P (Z.to_N x)) in *. set (b:=exN P (Z.to_N x)) in *.
 assert (Price:trainPriceB P (hK ka) x).
 { split;[exact Y|]. split;[exact Max|]. intros [_ Hi].
   destruct (base_seed ka x 8 K Mod) as [Dg Gd]. fold P in Dg,Gd.
   change (8*scale P-chargeAt P x) with (startT P x) in Dg,Gd. apply Gd.
   destruct (Z_le_gt_dec 0 (startT P x)) as [Ok|Neg];[exact Ok|].
   pose proof (scale_pos P) as Sp.
   pose proof (far_enough _ _ _ _ _ _ Dg (first_clock P (startT P x) ltac:(clear - Neg P Sp x;lia))
     ltac:(pose proof (proj1 Dg);(clear - H P x;lia)) ltac:(clear - Neg P x;lia)) as Far.
   unfold startT,marginSize in *. clear - Far Hi P x;lia. }
 destruct (train_mergeB P 4 (ka+4) (hK ka) (clK ka) (regP ka K) ltac:(lia) (mwin_K ka K)
    x a b (sixGap P-4)%N [] [] a b Price Mod (crosses_nil _ _ _ _ S1) C)
   as (j & m & H & rho & v & (_ & _ & Run) & (I & Path) & OG & PE).
 exists rho,v. split;[exact I|]. split.
 { unfold demand,billM,lin3e212_merge.debit. fold P x.
   rewrite (used_psi (FE (PEof P) tE) rho rho (or_introl eq_refl)
       ltac:(change (rho<=LpN (PEof P)-1)%N;clear - I;lia) (N.le_refl _)).
   rewrite N.sub_diag,PE. reflexivity. }
 split;[exact OG|]. split.
 { unfold billM,lin3e212_merge.debit,sizeM. fold P x. rewrite p4_eq.
   exact (bill_ceiling P (szPL ka 0 K) x Max). }
 specialize (Run (ls l (btoks (blocks ka i t)))
    (trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat (N.of_nat w)) *> r))).
 specialize (Path (N.of_nat w) (ls l (btoks (blocks ka i t))) r ltac:(clear - W;lia)).
 replace (N.to_nat (N.of_nat w-4)) with (w-4)%nat in Path by (clear;lia).
 unfold before_merge,Arr,trainS. fold P x a b.
 unfold sixGap in Run. rewrite lin3e0_fastphi.LpF_eq in Run.
 exact (evstep_progress_trans _ _ _ _ Run Path).
Qed.
End lin3v04_base.

Module lin3v04_tail.
Import lin3e221_loop lin3r_rules lin3e308_test lin3e368_origin lin3e92_inv lin3e35_kap lin3e700_space lin3e787_after lin3e787_stop lin3e787_pair
 lin3f01_site lin3e701_range lin3v02_merge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Theorem tail_merge_base n q rear c :
 let ka:=level n in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 (15*deficit ka (j+2) (2+S d)<=352*4^Z.of_nat (PK ka))%Z ->
 pairSite n q rear MergeTwo c ->
 exists dst,c -[tm]->* dst /\ tailSite n q rear MergeTwo dst.
Proof.
 intros ka j d Room Test Max Site.
 apply (tail_merge_full n q rear c Room Test);[|exact Site].
 destruct (turn_facts n q Room) as (K & J & E & _). fold ka in K,J,E.
 pose proof (four_valid _ _ _ E) as V. fold j d in V.
 assert (V2:valOKh ka (j+2) (2+S d)) by (apply V;lia).
 apply (lin3v04_base.base_merge ka (j+2) (S d) K V2);[|exact Max].
 destruct Site as (_ & s & m & _ & _ & After).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 exact (proj1 After).
Qed.
End lin3v04_tail.

Module lin3v08_bill.
Import lin3b1_jump lin3e9_unit lin3e20_zone lin3e27_merge lin3e35_kap lin3e38_sz lin3e38_lvl lin3e39_sz lin3e42_fast lin3e223_place lin3e722_cap
 lin3e722_gap lin3e105_skel lin3e221_blocks lin3e223_token lin3e92_inv lin3f14_gap lin3e723_word lin3e131_tgw lin3e51_wakef lin3e213_pair
 lin3e220_choice lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma full_price_arith Y XX X P L xt w x bill h :
 2048*XX<=Y -> 0<X<=XX -> 3*L=4*X-1 -> 0<=P -> 12*P+4<=4*X ->
 4*Y<=xt-2<=32*Y -> (xt-2) mod 4=3 -> 0<=x<=8*X ->
 w=xt+2-32*L+12*P+4*x ->
 0<=bill<1024*XX -> bill mod 4=0 -> 0<=h<=1024*XX -> h mod 4=0 ->
 Y<=w-8-bill-h<=64*Y /\ (w-8-bill-h) mod 4=3.
Proof.
 intros U X0 EL P0 PA T1 T3 x0 Ew S0 S4 B0 B4.
 split;[lia|].
 pose proof (Z.div_mod (xt-2) 4 ltac:(lia)) as D1. rewrite T3 in D1.
 pose proof (Z.div_mod bill 4 ltac:(lia)) as D2. rewrite S4 in D2.
 pose proof (Z.div_mod h 4 ltac:(lia)) as D3. rewrite B4 in D3.
 replace (w-8-bill-h) with (3+((xt-2)/4-8*L+3*P+x-1-bill/4-h/4)*4) by lia.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
Theorem full_price k j d X :
 (3<=k)%nat ->
 4*p4 (upperP k)<=Z.of_N X-2<=32*p4 (upperP k) -> (Z.of_N X-2) mod 4=3 ->
 enables k j d -> enables k (j+2) (S d) -> valOKh k (j+2) (2+S d) ->
 15*lin3e701_range.deficit k (j+2) (2+S d)<=352*4^Z.of_nat (PK k) ->
 let w:=lowerGap k j d X in let p:=(2*PK k+3)%nat in
 let cr:=N.of_nat (residueM k (j+2) (2+S d) w) in
 bchk p cr=true /\ p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k) /\
 rN (cr-bneed p)=3%nat.
Proof.
 intros K T T3 One Two V2 Def w p cr.
 pose proof (lin3f16_price.enabled_rem k j d K One) as X0. cbv zeta in X0.
 destruct (remT_range k K (j+2) (2+S d) ltac:((clear; lia)) (valOKh_exp k K _ _ V2) (proj2 Two)) as (A1 & _).
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 pose proof (scale_four k K) as M.
 pose proof (proj1 R) as L. pose proof (proj1 (proj2 R)) as HC.
 pose proof (lin3e38_sz.A_big _ L) as A. pose proof (lin3e38_sz.L_A _ L) as EL.
 pose proof (lin3e38_sz.n_A _ L) as NA.
 destruct (lin3f16_price.word_cost (PK k) M) as (Cost & Digit).
 pose proof (paid_space (PK k) ltac:(destruct L;(clear - H;lia))) as Sp. rewrite p4_eq in Sp.
 change (Pnx (PK k)) with (upperP k) in Sp.
 pose proof (og_full _ R) as Og. cbv zeta in Og. pose proof (OGPE_R _ L) as Ope.
 assert (Pd:PEc (S (PK k)) (KR (PK k)) true mod 4=0) by (rewrite <-(PEf_eq _ R);unfold PEf;(clear; lia)).
 assert (Md:exists z,Z.of_nat (PK k)=4*z).
 { apply Nat.mod_divide in M;[|(clear;lia)]. destruct M as [z E]. exists (Z.of_nat z). (clear - E; lia). }
 pose proof (lin3v04_base.bill_ceiling (PK k) (lin3e104_cst.szPL k 0 K) (remT k (j+2) (2+S d)) Def) as Ceil.
 pose proof (lin3e39_sz.psiE0_R (PK k) L HC) as Ps.
 pose proof (lin3e39_sz.cOv_R (PK k) L HC) as Cv.
 replace (2*S (PK k)+2)%nat with (PEof (PK k)) in Ps,Cv by (unfold PEof;(clear; lia)).
 rewrite Ps in Ceil.
 replace (Z.of_nat (PEof (PK k))) with (Z.of_nat (PK k)+Z.of_nat (PK k)+4) in Ceil by (unfold PEof;(clear; lia)).
 rewrite !Z.pow_add_r in Ceil by (clear; lia). change (4^4) with 256 in Ceil.
 set (hh:=Z.of_N (bneed p)) in *.
 set (x:=remT k (j+2) (2+S d)) in *. set (a:=remT k j (2+d)) in *.
 set (Av:=4^Z.of_nat (PK k)) in *. set (E:=PEc (S (PK k)) (KR (PK k)) true) in *.
 set (O:=OGc (S (PK k)) (KR (PK k)) true) in *. set (L0:=Z.of_N (LpN (PK k))) in *.
 set (Y:=p4 (upperP k)) in *.
 set (bill:=128*Av*x+E+(14*Z.of_nat (PK k)+36)).
 assert (AX:0<Av<=Av*Av) by (clear - A Av Ceil E EL L0 NA O Og Ope Pd X0 a x; nia).
 assert (H0:0<=Av*x) by (apply Z.mul_nonneg_nonneg;(first [clear - A A1 Av x; lia | clear - A Av; lia | clear - A1 x; lia | lia])).
 assert (B0:0<=bill<1024*(Av*Av)) by (unfold bill;(clear - A AX Av Ceil E EL H0 L0 O Og Ope Pd x;lia)).
 assert (B4:bill mod 4=0).
 { destruct Md as [z Md]. pose proof (Z.div_mod E 4 ltac:(clear - Av B0 bill;lia)) as D1. rewrite Pd in D1.
   unfold bill. replace (128*Av*x+E+(14*Z.of_nat (PK k)+36)) with ((32*(Av*x)+E/4+14*z+9)*4) by (clear - Av B0 D1 E Md bill x;lia).
   apply Z.mod_mul. clear - Av B0 bill;lia. }
 assert (Y0:0<Y) by (unfold Y;rewrite p4_eq;apply Z.pow_pos_nonneg;(clear - Av B0 bill; lia)).
 assert (Ew:Z.of_nat w=Z.of_N X+2-32*L0+12*Z.of_nat (PK k)+4*a).
 { unfold w,lowerGap. fold L0 a. (clear - A AX Av B0 B4 Ceil E EL L0 Pd Sp T T3 X0 Y a bill x; lia). }
 destruct (full_price_arith Y (Av*Av) Av (Z.of_nat (PK k)) L0 (Z.of_N X) _ a bill hh
   Sp AX EL ltac:(clear - Av B0 bill;lia) NA T T3 X0 Ew B0 B4 Cost Digit) as (Q1 & Q2).
 assert (Ec:Z.of_N cr=Z.of_nat w-8-bill).
 { unfold cr,residueM,lin3e220_branches.remain,lin3e220_choice.signedM,lin3e220_merge.billM,lin3e212_merge.debit. change (lin3e213_pair.sizeM k) with (PEof (PK k)). rewrite Cv.
   fold x Av E. rewrite Ps. unfold bill. (clear - A Av B0 B4 E EL Ew L0 Pd Q1 Q2 Sp T3 Y a bill hh p w x; lia). }
 assert (Ev:Z.of_N (cr-bneed p)=Z.of_nat w-8-bill-hh) by (unfold hh;(clear - A Av B0 B4 E Ec Pd Q1 Q2 Sp Y bill cr hh p w x; lia)).
 split.
 { apply bchk_fz;[exact (child_length _ HC)|unfold p;(clear - Av B0 B4 E Ev Pd Q2 bill cr hh p w x; lia)|]. unfold hh in *. (clear - Av B0 B4 E Ec Ev Pd bill cr p w x; lia). }
 split;[rewrite Ev;exact Q1|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
 rewrite Ev. exact Q2.
Qed.
End lin3v08_bill.

Module lin3x05_good.
Import lin3e28_merge lin3e774_residue lin3e774_clock lin3e774_land lin3e38_lvl lin3e772_index lin3e9_inv lin3e774_third lin3e38_win lin3e38_k2
 lin3e20_zone lin3e35_kap.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma first_digit k x :
 let P:=PL k 1 in let h:=(k+5)%nat in let M:=scale (S (S h)) in
 (3<=k)%nat -> x mod mZ h=c2K k ->
 exists d z,startT P x=d+z*M /\ marginSize P<d /\ d+marginSize P<M /\ marginSize P<scale h.
Proof.
 intros P h M K R.
 pose proof (P2_u k K) as U. pose proof (P2_ka k K) as Size. change (Pnx (PK k)) with P in U,Size.
 pose proof (c2z3 k K) as W.
 pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as B.
 pose proof (Z.div_mod (c2z k) (mZ h) ltac:(pose proof (mZ_pos h);lia)) as C.
 rewrite R in B. change (c2z k=mZ h*(c2z k/mZ h)+c2K k) in C.
 destruct (scale_div (S (S h)) P ltac:(unfold h;lia)) as [v E]. fold M in E.
 assert (Em:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
 exists (-(12*Z.of_nat P+16+4*c2z k)),(8*v+c2z k/mZ h-x/mZ h).
 split.
 - unfold startT,chargeAt. rewrite Em in E |- *.
   replace ((8*v+c2z k/mZ h-x/mZ h)*(4*mZ h)) with
     (8*(v*(4*mZ h))+4*(mZ h*(c2z k/mZ h))-4*(mZ h*(x/mZ h))) by ring. clear - B C E P R h;lia.
 - assert (Mh:scale h=1024*4^Z.of_nat k) by (unfold h;rewrite scale_add,Z.mul_comm;reflexivity).
   assert (K3:64<=4^Z.of_nat k) by (change 64 with (4^3);apply Z.pow_le_mono_r;lia).
   unfold marginSize,M. rewrite !scaleS,Mh. lia.
Qed.
Theorem first_good k x :
 let P:=PL k 1 in let h:=(k+5)%nat in
 (3<=k)%nat -> x mod mZ h=c2K k -> middle P x -> good P h (startT P x).
Proof.
 intros P h K R [Lo Hi].
 pose proof (P2_ka k K) as J. change (Pnx (PK k)) with P in J.
 assert (Size:(3*h+4<=P)%nat) by (unfold h;lia).
 pose proof (first_digit k x K R) as E.
 assert (D:digits P h (startT P x)) by exact (conj Size E).
 assert (A:clock P (startT P x) 0 P (startT P x)) by (apply first_clock;unfold startT;lia).
 assert (X:0<=startT P x).
 { destruct (Z_le_gt_dec 0 (startT P x));[lia|].
   pose proof (far_enough _ _ _ _ _ _ D A ltac:(lia) ltac:(lia)).
   unfold startT,marginSize in *. lia. }
 split;[exact D|]. split;[exact X|].
 set (M:=scale (S (S h))). set (a:=chargeAt P (c2K k)).
 assert (W:mwin false P h h (Z.to_N (a mod M))=true) by exact (mwin2_K k K).
 destruct (scale_div (S (S h)) P ltac:(clear - J K M P Size a h;lia)) as [v V]. fold M in V.
 assert (F:startT P x= -a+(8*v-x/mZ h)*M).
 { pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as U.
   rewrite R in U. unfold startT,a,chargeAt. rewrite V.
   assert (M4:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
   rewrite M4. clear - J K M M4 P R Size U a h;nia. }
 split.
 - exact (from_window P h a _ W X (ex_intro _ _ F)).
 - apply (from_window P h a _ W);[pose proof (scale_pos (S (S P)));(clear - F H M P X a h;lia)|].
   exists (8*v-x/mZ h+16*v). rewrite F,(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
End lin3x05_good.

Module lin3v04_res.
Import lin3b1_jump lin3e9_unit lin3e774_residue lin3e775_bill lin3e775_walk lin3e17_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR.
Lemma qK_res p : exists c, Z.of_N (qK p)=4*c+2*Z.of_nat p.
Proof.
 induction p as [|p [c IH]];[exists 0;reflexivity|].
 pose proof (LpN_Z (S p)) as EL.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in EL by lia.
 cbn [qK]. rewrite N2Z.inj_add,N2Z.inj_mul,IH. change (Z.of_N 6) with 6.
 set (L:=Z.of_N (LpN (S p))) in *. set (a:=4^Z.of_nat p) in *.
 exists (c+(L-1)/4*6+1).
 assert (E:L=4*((L-1)/4)+1).
 { pose proof (Z.div_mod (L-1) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (L-1) 4 ltac:(lia)). lia. }
 lia.
Qed.
Theorem short_token_res n T : (1<=n)%nat -> T mod 4=0 -> shortToken n n T mod 4=2.
Proof.
 intros N1 HT. unfold shortToken,shortE,evenValue. change (hdd true) with O.
 destruct (qK_res (n-1)) as [c ->].
 set (s:=scale (n+n-2)). set (v:=afterValue n (T+scale (S n))).
 pose proof (Z.div_mod T 4 ltac:(lia)) as DT. rewrite HT in DT.
 replace (2048*s*(Z.of_nat 0+1)+12-32*v+(4*c+2*Z.of_nat (n-1))-T-2*Z.of_nat n+10+2*Z.of_nat (n+n+3))
   with (2+4*(512*s-8*v+c+Z.of_nat n-T/4+6)) by lia.
 set (y:=512*s-8*v+c+Z.of_nat n-T/4+6).
 replace (2+4*y) with (2+y*4) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.
End lin3v04_res.

Module lin3v04_short.
Import lin3b1_jump lin3e9_unit lin3e774_residue lin3e38_sz lin3e775_bill lin3e775_walk lin3e17_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR.
Lemma short_token_large n T : RegSz n -> T<0 -> 8*scale n<=shortToken n n T.
Proof.
 intros HR Neg. unfold shortToken,shortE,evenValue,afterValue. change (hdd true) with O.
 pose proof (cK_closed n) as EcK. pose proof (L_A n HR) as EL. pose proof (A_big n HR) as EB.
 fold (scale n) in EL,EB.
 assert (E3:16^Z.of_nat (S n)=16*(scale n*scale n)).
 { unfold scale. change 16 with (4 ^ 2) at 1. rewrite <- Z.pow_mul_r by lia.
   replace (2 * Z.of_nat (S n)) with (Z.of_nat n + Z.of_nat n + 2) by lia.
   rewrite !Z.pow_add_r by lia. change (4 ^ 2) with 16. ring. }
 fold (scale (S n)) in EcK. rewrite E3,scaleS in EcK.
 assert (N1:(1<=n)%nat) by (pose proof (proj1 HR);lia).
 assert (E2:16*scale (n+n-2)=scale n*scale n).
 { replace (n+n-2)%nat with ((n-1)+(n-1))%nat by lia. rewrite scale_add.
   replace n with (S (n-1)) at 3 4 by lia. rewrite scaleS. ring. }
 rewrite (scaleS n).
 pose proof (N2Z.is_nonneg (qK (n-1))) as Q0.
 revert EcK EL EB E2 Q0. generalize (cK n) (Z.of_N (LpN n)) (scale (n+n-2)) (Z.of_N (qK (n-1))) (scale n).
 intros cK L s2 qk X EcK EL EB E2 Q0.
 assert (H1:X*(3*L)=X*(4*X-1)) by (rewrite EL;reflexivity).
 assert (X0:0<=X) by lia.
 assert (H2:X*T<=X*(-1)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 lia.
Qed.
End lin3v04_short.

Module lin3v08_short.
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3d28_dd lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone lin3e525_tick
 lin3e774_residue lin3e774_clock lin3e774_switch lin3e775_seed lin3e35_hcr lin3e772_index lin3e38_sz lin3e35_kap lin3v04_land lin3e35_wok
 lin3e212_merge lin3e213_pair lin3e221_blocks lin3e92_inv lin3e448_cross lin3e701_range lin3e775_base lin3e775_drop lin3e775_bill lin3e775_walk
 lin3e775_budget lin3e17_ret lin3d40_bridge lin3e37_lean lin3e223_place lin3e223_token lin3e216_room lin3e213_train lin3e17_law lin3e35_cst
 lin3e83_law lin3v04_base lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque KR lin3e570_row.rowIn.
Lemma short_even_pos n T : RegSz n -> T<0 -> 0<=shortE n n T /\ shortE n n T mod 4=0.
Proof.
 intros HR Neg. unfold shortE,evenValue,afterValue. change (hdd true) with O.
 split.
 - pose proof (cK_closed n) as EcK. pose proof (L_A n HR) as EL. pose proof (A_big n HR) as EB.
   fold (scale n) in EL,EB.
   assert (E3:16^Z.of_nat (S n)=16*(scale n*scale n)).
   { unfold scale. change 16 with (4 ^ 2) at 1. rewrite <- Z.pow_mul_r by lia.
     replace (2 * Z.of_nat (S n)) with (Z.of_nat n + Z.of_nat n + 2) by lia.
     rewrite !Z.pow_add_r by lia. change (4 ^ 2) with 16. ring. }
   fold (scale (S n)) in EcK. rewrite E3,scaleS in EcK.
   assert (N1:(1<=n)%nat) by (pose proof (proj1 HR);lia).
   assert (E2:16*scale (n+n-2)=scale n*scale n).
   { replace (n+n-2)%nat with ((n-1)+(n-1))%nat by lia. rewrite scale_add.
     replace n with (S (n-1)) at 3 4 by lia. rewrite scaleS. ring. }
   rewrite (scaleS n).
   revert EcK EL EB E2. generalize (cK n) (Z.of_N (LpN n)) (scale (n+n-2)) (scale n).
   intros cK L s2 X EcK EL EB E2.
   assert (H1:X*(3*L)=X*(4*X-1)) by (rewrite EL;reflexivity).
   assert (X0:0<=X) by lia.
   assert (H2:X*T<=X*(-1)) by (apply Z.mul_le_mono_nonneg_l;lia).
   assert (H3:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
   lia.
 - set (s:=scale (n+n-2)). set (v:=scale n*(T+scale (S n)+6*Z.of_N (LpN n)-6)-cK n).
   replace (2048*s*(Z.of_nat 0+1)+12-32*v) with ((512*s+3-8*v)*4) by lia.
   apply Z.mod_mul. lia.
Qed.
Lemma short_cost_form n T : ChSz n -> shortCost n n T=shortE n n T+6*Z.of_nat n+12.
Proof.
 intros (_ & K1 & _). unfold shortCost. cbv zeta.
 replace (n+n+3)%nat with (S (2*n+2)) by lia.
 rewrite lin3e35_cst.psiE_gen.
 pose proof (lin3e35_cst.cOv_gen (2*n+2)) as C.
 replace (S (2*n+2)) with (2*n+3)%nat in C |- * by lia. rewrite K1 in C.
 clear - C;lia.
Qed.
End lin3v08_short.

Module lin3xd0_contact.
Import lin3b1_jump lin3d28_dd lin3s7_blk lin3e9_unit lin3e9_inv lin3e20_zone lin3e525_tick lin3e775_clock lin3e774_residue lin3e28_merge lin3e772_res
 lin3e774_clock lin3e774_land lin3e774_third lin3e775_short lin3e775_fit lin3e775_seed lin3e35_hcr lin3e772_index lin3e767_cross lin3e38_sz
 lin3e35_kap lin3e775_base lin3e775_drop lin3e775_finish lin3e775_walk lin3e38_lvl lin3e38_win lin3e38_k2 lin3x05_good.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR lin3e570_row.rowIn.
Theorem root_seed k x b :
 let P:=PL k 1 in let h:=(k+5)%nat in let T:=b*scale P-chargeAt P x in
 (3<=k)%nat -> x mod mZ h=c2K k ->
 digits P h T /\ (0<=T -> good P h T).
Proof.
 intros P h T K R.
 pose proof (P2_ka k K) as J. change (Pnx (PK k)) with P in J.
 assert (Size:(3*h+4<=P)%nat) by (unfold h;lia).
 set (M:=scale (S (S h))). set (a:=chargeAt P (c2K k)).
 destruct (scale_div (S (S h)) P ltac:(lia)) as [v V]. fold M in V.
 assert (D:digits P h T).
 { destruct (first_digit k x K R) as (d & z & E & L & U & H). fold P h M in E,L,U,H.
   split;[assumption|]. exists d,(z+(b-8)*v). split;[|exact (conj L (conj U H))].
   unfold T. unfold startT in E. rewrite V in E |- *. (clear - E J K M P Size h; nia). }
 split;[exact D|]. intro X. split;[exact D|]. split;[exact X|].
 assert (W:mwin false P h h (Z.to_N (a mod M))=true) by exact (mwin2_K k K).
 assert (F:T= -a+(b*v-x/mZ h)*M).
 { pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as U.
   rewrite R in U. unfold T,a,chargeAt. rewrite V.
   assert (M4:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
   rewrite M4. (clear - J K M M4 P R Size U a h; nia). }
 split.
 - exact (from_window P h a _ W X (ex_intro _ _ F)).
 - apply (from_window P h a _ W);[pose proof (scale_pos (S (S P)));(clear - F H M P T X a h; lia)|].
   exists (b*v-x/mZ h+16*v). rewrite F,(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
End lin3xd0_contact.

Module lin3xd0_row.
Import lin3e15_ucls lin3e41_tow lin3e276_trail lin3r_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e11_inv
 lin3e17_ret lin3e20_asc lin3e20_zone lin3e34_tr lin3e525_tick lin3e525_pass lin3e40_cross lin3e767_cross lin3e38_sz lin3e223_place lin3e280_gap
 lin3e672_lean lin3e774_residue lin3e38_lvl lin3e257_measured.
Local Open Scope Z_scope.
Definition shortScan d r rs :=
 let P:=dP d in let x:=lastPaid P r rs in
 LvD d /\ RegSz P /\ (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) /\
 tested (dcl d) P (dlo d) (AP P) r rs /\ 0<=x.
Lemma cross_short d r rs s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in let x:=lastPaid P r rs in
 shortScan d r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b (L-ue (dcl d))%N /\ (ue (dcl d)<=4096)%N /\
 contactData P x (sixGap P-ue (dcl d)) a b /\ left_labels P rs r s n Bs.
Proof.
 intros P L x (D & Reg & Gap & Paid & _) S0 R.
 pose proof D as (HP & _ & Cl & LO & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & J).
 assert (K4:(4<=P)%nat) by (destruct Reg as [T _];unfold P;lia).
 fold P in Gap,Paid,J.
 destruct (tested_cross _ _ _ _ _ _ L K4 LO Gap Paid J) as (V & Q & X & Z0 & _).
 fold P in Q,X,Z0,V. change (last (newL P r rs) 0) with x in X,Z0.
 rewrite <-R in V.
 destruct Cl as (OK & Run & Bound).
 destruct (crossU_last (dcl d) P (gapsOf P rs) L s n G OK Run ltac:(lia) ltac:(lia) S0 V)
   as (Bs & a & b & HX & Hs1 & ERe & EU & EBl).
 cbv zeta in ERe,EU,EBl. rewrite R in ERe,EU,EBl. rewrite Q in EBl. rewrite X in ERe,EU.
 assert (HL6:(126<=6*LpN P)%N) by (clear - K4;destruct P as [|[|p]];[lia|lia|];rewrite !LpN_S;pose proof (LpN_pos p);lia).
 assert (EL6:L=(6*LpN P)%N) by (unfold L;rewrite lin3e0_fastphi.LpF_eq;reflexivity).
 exists Bs,a,b. split;[exact HX|]. split;[clear - Bound;lia|]. split.
 - change (sixGap P) with L. split;[exact Hs1|]. split;[rewrite EL6;clear - Bound HL6;lia|].
   split;[|exact EU]. unfold gz in ERe. revert ERe. rewrite EL6.
   generalize (bOf (S P) a). revert HL6 Bound. generalize (LpN P),(ue (dcl d)). clear. intros. lia.
 - unfold left_labels. rewrite EBl,<-(KR_KU P ltac:(lia)). reflexivity.
Qed.
End lin3xd0_row.

Module lin3xh4_merge.
(* Numbers of the short merge at the contact of pair two, 352 < c <= 412: the sizes and residues of the shorter child and of its token. *)
(* Numbers of the shorter child after n of the p levels are left, q + n = 2p. *)
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3d28_dd lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone lin3e525_tick
 lin3e774_residue lin3e774_clock lin3e774_switch lin3e775_seed lin3e35_hcr lin3e772_index lin3e38_sz lin3e35_kap lin3v04_land lin3e35_wok
 lin3e212_merge lin3e213_pair lin3e221_blocks lin3e92_inv lin3e448_cross lin3e701_range lin3e775_base lin3e775_drop lin3e775_bill lin3e775_walk
 lin3e775_budget lin3e17_ret lin3d40_bridge lin3e37_lean lin3e223_place lin3e223_token lin3e216_room lin3e213_train lin3e17_law lin3e35_cst
 lin3e83_law lin3v04_base lin3e93_sweep lin3e775_clock lin3e775_finish.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR lin3e570_row.rowIn.
Lemma scale_sum p q n : (q+n=2*p)%nat -> (1<=p)%nat ->
 scale q*scale n=scale p*scale p /\ 16*scale (q+n-2)=scale p*scale p.
Proof.
 intros J P1. rewrite <-!scale_add. split;[f_equal;lia|].
 replace (p+p)%nat with (S (S (q+n-2))) by lia. rewrite !scaleS. ring.
Qed.
Lemma even_value p q n T : (q+n=2*p)%nat -> (1<=p)%nat ->
 15*shortE q n T= -(480*(scale n*T))+256*(scale n*scale n)-76.
Proof.
 intros J P1. destruct (scale_sum p q n J P1) as (E1 & E2).
 unfold shortE,evenValue,afterValue. change (hdd true) with O.
 pose proof (cK_closed n) as EcK. pose proof (LpN_Z n) as EL.
 fold (scale (S n)) in EL,EcK.
 assert (E3:16^Z.of_nat (S n)=16*(scale n*scale n)).
 { unfold scale. change 16 with (4 ^ 2) at 1. rewrite <- Z.pow_mul_r by lia.
   replace (2 * Z.of_nat (S n)) with (Z.of_nat n + Z.of_nat n + 2) by lia.
   rewrite !Z.pow_add_r by lia. change (4 ^ 2) with 16. ring. }
 rewrite E3 in EcK. rewrite (scaleS n) in EcK,EL. rewrite (scaleS q).
 assert (E4:scale n*(3*Z.of_N (LpN n))=scale n*(4*scale n-1)) by (rewrite EL;reflexivity).
 replace (scale n*(T+4*scale q+6*Z.of_N (LpN n)-6)) with (scale n*T+4*(scale q*scale n)+2*(scale n*(3*Z.of_N (LpN n)))-6*scale n) by ring.
 rewrite E1,E4. revert E2 EcK.
 generalize (cK n) (scale (q+n-2)) (scale p*scale p). intros c s x E2 EcK.
 replace (scale n*(4*scale n-1)) with (4*(scale n*scale n)-scale n) by ring. lia.
Qed.
Lemma even_mod q n T : shortE q n T mod 4=0.
Proof.
 unfold shortE,evenValue. change (hdd true) with O.
 set (s:=scale (q+n-2)). set (v:=afterValue n (T+scale (S q))).
 replace (2048*s*(Z.of_nat 0+1)+12-32*v) with ((512*s+3-8*v)*4) by lia. apply Z.mod_mul. lia.
Qed.
Lemma token_mod p q n T : (q+n=2*p)%nat -> (1<=n)%nat -> T mod 4=0 -> shortToken q n T mod 4=2.
Proof.
 intros J N1 HT. unfold shortToken. destruct (lin3v04_res.qK_res (n-1)) as [c ->].
 pose proof (Z.div_mod T 4 ltac:(lia)) as DT. rewrite HT in DT.
 pose proof (Z.div_mod (shortE q n T) 4 ltac:(lia)) as DE. rewrite even_mod in DE.
 replace (shortE q n T+(4*c+2*Z.of_nat (n-1))-T-2*Z.of_nat q+10+2*Z.of_nat (q+n+3))
  with (2+(shortE q n T/4+c+Z.of_nat n-T/4+3)*4) by lia.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
End lin3xh4_merge.

Module lin3xu2_seed.
(* Numbers only.
   `windowed P h x`: the price's residue premise, once for all seeds: the digit form of 24X - A and the window test of A mod 4^(h+2).
   Every seed 24X - A + z 4^(h+2) then has the digit form and is `good` when nonnegative (window_seed).
   `track p x t n T`: lin3e774_clock.clock plus the exact value of T after t train markers (15T - 8 4^n = 4^t (15x - 8 4^p)); it is
   stable under a shift of the seed (track_shift), which is why strip j of the cascade is strip j-1 at a lowered price.
   `raise r j`: what j extra drops add to the seed: 2 4^(r+1) + 2 4^r + ... (j terms) = (8/3)(4^(r+1) - 4^(r+1-j)). *)
Import lin3b1_jump lin3e28_merge lin3e772_res lin3e774_residue lin3e774_clock lin3e774_land lin3e774_third lin3e772_index lin3e35_hcr lin3e775_seed
 lin3e775_clock lin3e777_clock.
Local Open Scope Z_scope.
Definition windowed P h x :=
 digits P h (lowStart P x) /\ mwin false P h h (Z.to_N (chargeAt P x mod scale (S (S h))))=true.
Definition reseed P h x s := exists z,s=lowStart P x+z*scale (S (S h)).
Theorem window_seed P h x s : windowed P h x -> reseed P h x s -> digits P h s /\ (0<=s -> good P h s).
Proof.
 intros [D W] [z E]. set (M:=scale (S (S h))) in *.
 pose proof (proj1 D) as Size.
 destruct (scale_div (S (S h)) P ltac:(lia)) as [v V]. fold M in V.
 assert (D1:digits P h s).
 { destruct D as (_ & d & y & F & L & U & H). split;[exact Size|]. exists d,(y+z).
   split;[|exact (conj L (conj U H))]. fold M in F |- *. rewrite E,F. ring. }
 assert (F:s= -chargeAt P x+(24*v+z)*M) by (rewrite E;unfold lowStart;rewrite V;ring).
 split;[exact D1|]. intro X. split;[exact D1|]. split;[exact X|]. split.
 - exact (from_window P h _ _ W X (ex_intro _ _ F)).
 - apply (from_window P h (chargeAt P x) _ W);[pose proof (scale_pos (S (S P)));lia|].
   exists (24*v+z+16*v). rewrite F,(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
Lemma reseed_start P h x : reseed P h x (lowStart P x).
Proof. exists 0. ring. Qed.
Lemma reseed_add P h x s c r : reseed P h x s -> (h<r)%nat -> reseed P h x (s+c*scale (S r)).
Proof.
 intros [z E] H. destruct (scale_div (S (S h)) (S r) ltac:(lia)) as [v V].
 exists (z+c*v). rewrite E,V. ring.
Qed.

Fixpoint raise (r j:nat) : Z := match j with O => 0 | S i => 2*scale (S r)+raise (r-1) i end.
Lemma raise_closed j : forall r,(j<=S r)%nat -> 3*raise r j=8*(scale (S r)-scale (S r-j)).
Proof.
 induction j as [|j IH];intros r H;cbn [raise].
 - rewrite Nat.sub_0_r. ring.
 - destruct r as [|r].
   + assert (j=O) by lia. subst j. cbn [raise]. change (scale 1) with 4. change (scale (1-1)) with 1. reflexivity.
   + replace (S r-1)%nat with r by lia. specialize (IH r ltac:(lia)).
     replace (S (S r)-S j)%nat with (S r-j)%nat by lia. rewrite (scaleS (S r)). lia.
Qed.
Lemma raise_scale k j r : (j<=S r)%nat -> raise (r+k) j=scale k*raise r j.
Proof.
 intro H. pose proof (raise_closed j r H) as A. pose proof (raise_closed j (r+k) ltac:(lia)) as B.
 replace (S (r+k)) with (k+S r)%nat in B by lia. replace (k+S r-j)%nat with (k+(S r-j))%nat in B by lia.
 rewrite !scale_add in B. nia.
Qed.
Lemma raise_nonneg j : forall r,0<=raise r j.
Proof. induction j as [|j IH];intro r;cbn [raise];[lia|]. pose proof (IH (r-1)%nat). pose proof (scale_pos (S r)). lia. Qed.
Lemma raise_last j : forall r,(j<=r)%nat -> raise r (S j)=raise r j+2*scale (S (r-j)).
Proof.
 induction j as [|j IH];intros r H.
 - cbn [raise]. rewrite Nat.sub_0_r. ring.
 - change (raise r (S (S j))) with (2*scale (S r)+raise (r-1) (S j)). rewrite IH by lia. cbn [raise].
   replace (r-1-j)%nat with (r-S j)%nat by lia. ring.
Qed.

Definition track p x t n T := clock p x t n T /\ 15*T-8*scale n=scale t*(15*x-8*scale p).
Lemma track_first p x : 15*x<8*scale p -> track p x 0 p x.
Proof. intro H. split;[exact (first_clock p x H)|]. change (scale 0) with 1. ring. Qed.
Lemma track_next p x t n T : track p x t (S n) T -> track p x (S t) n (4*T-2*scale (S n)).
Proof.
 intros [C E]. split;[exact (next_clock _ _ _ _ _ C)|].
 rewrite (scaleS t). rewrite (scaleS n) in E |- *. lia.
Qed.
Lemma track_below p x t n T : track p x t n T -> 15*x<8*scale p.
Proof. intros [[_ [D _]] E]. pose proof (scale_pos t). nia. Qed.
Lemma track_shift p x t n T s : track p x t n T -> 15*(x+s)<8*scale p -> track p (x+s) t n (T+scale t*s).
Proof.
 intros [[P [D R]] E] H. pose proof (scale_pos t) as Q.
 assert (F:15*(T+scale t*s)-8*scale n=scale t*(15*(x+s)-8*scale p)) by lia.
 split;[|exact F]. split;[exact P|]. split;[nia|].
 destruct (Nat.eqb_spec t 0) as [Z|Z].
 - subst t. change (scale 0) with 1. lia.
 - destruct R as (m & M & V). exists m. split;[exact M|]. rewrite Z.mul_add_distr_l,<-Z.add_assoc,(Z.add_comm (scale t*s)),Z.add_assoc,V. ring.
Qed.
Lemma track_slope p x t n T s : track p x t n T -> (8*scale p<=15*(x+s) <-> 8*scale n<=15*(T+scale t*s)).
Proof. intros [_ E]. pose proof (scale_pos t) as Q. split;intro H;nia. Qed.

(* seek: the reached marker and value do not depend on the label, and shifting the start shifts the reached state *)
Lemma seek_label n : forall T v w,fst (seek n T v)=fst (seek n T w).
Proof. induction n as [|n IH];intros T v w;cbn [seek];[reflexivity|]. destruct (T <? 0);[reflexivity|apply IH]. Qed.
Lemma seek_le n : forall T v,(fst (fst (seek n T v))<=n)%nat.
Proof. induction n as [|n IH];intros T v;cbn [seek];[cbn;lia|]. destruct (T <? 0);[cbn;lia|]. pose proof (IH (4*T-2*scale (S n)) (v+3*T)). lia. Qed.
Lemma seek_shift d : 0<=d -> forall n T v w,
 let '(u,Y,_):=seek n T v in fst (seek n (T+d*1) w)=fst (seek u (Y+scale (n-u)*d) w).
Proof.
 intro D0. intros n T v w. rewrite Z.mul_1_r. revert d D0 T v w.
 induction n as [|n IH];intros d D0 T v w.
 - cbn [seek]. change (scale (0-0)) with 1. rewrite Z.mul_1_l. reflexivity.
 - cbn [seek]. destruct (Z.ltb_spec T 0) as [Neg|Pos].
   + rewrite Nat.sub_diag. change (scale 0) with 1. rewrite Z.mul_1_l. reflexivity.
   + rewrite (proj2 (Z.ltb_ge (T+d) 0)) by lia.
     specialize (IH (4*d) ltac:(lia) (4*T-2*scale (S n)) (v+3*T) w).
     pose proof (seek_le n (4*T-2*scale (S n)) (v+3*T)) as Le.
     destruct (seek n (4*T-2*scale (S n)) (v+3*T)) as [[u Y] v'] eqn:W. cbn [fst] in Le.
     replace (4*(T+d)-2*scale (S n)) with (4*T-2*scale (S n)+4*d) by ring.
     rewrite (seek_label n _ (w+3*(T+d)) w),IH.
     replace (S n-u)%nat with (S (n-u)) by lia. rewrite scaleS. do 2 f_equal. ring.
Qed.
End lin3xu2_seed.

Module lin3xu2_seek.
(* One round of the cascade, for a register of any size q = r + t behind t absorbed train markers. seek_low: from `pos` (register with the lower head digit) the register absorbs markers while its value is nonnegative and then drops the marker v: `freshAt`.
   wrap: from `freshAt` with a value too low for the shorter child, the full word runs down to the lower head digit: `pos` one size smaller, value T + 2 4^(q+1), label 6 LpN q + 2 + ...
   next_drop: both together: from one dropped marker to the next. *)
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val
 lin3e774_switch lin3e35_hcr lin3e35_kap lin3e35_cst lin3e774_residue lin3e774_clock lin3e774_land lin3e775_drop lin3e775_base lin3e775_mark
 lin3e775_clock lin3e777_clock lin3xu2_seed.
Local Open Scope Z_scope.
Local Opaque KR.
Definition halted p h x r n T v :=
 let t:=(p-n)%nat in let q:=(r+t)%nat in
 (h<n<=p)%nat /\ track p x t n T /\ T< -marginSize p /\ 6<=v /\ 6<=reserve q T /\
 aim (childWord q) (Z.to_N (reserve q T))=T+scale (S q).
Lemma reserve_big p q T : (q<=2*p)%nat -> T< -marginSize p -> 6<=reserve q T.
Proof. intros H N0. pose proof (kapG_le 3 q). unfold reserve. unfold marginSize in N0. lia. Qed.
Theorem seek_low p h x r :
 digits p h x -> (0<=x -> good p h x) -> (h<r<=p)%nat ->
 forall n t q a b G,
 let T:=lowAim q a G in
 track p x t n T -> q=(r+t)%nat -> (h<n)%nat -> T<scale (S (S q)) ->
 (a<=LpN (S q))%N -> (6<=G)%N -> (0<=T -> (2<=a)%N) ->
 let '(u,Y,v):=seek n T (label a b) in
 halted p h x r u Y v /\
 forall l rr,pos q a b G n l rr -[tm]->* freshAt (r+(p-u)) u Y v l rr.
Proof.
 intros D Good R0. pose proof (proj1 D) as Size.
 induction n as [|n IH];intros t q a b G T C Q H Cap B F I;[lia|].
 pose proof (proj1 (proj1 C)) as Sum.
 cbn [seek]. destruct (Z.ltb_spec T 0) as [Neg|A].
 - pose proof (far_enough _ _ _ _ _ _ D (proj1 C) ltac:(lia) Neg) as N0.
   pose proof (reserve_big p q T ltac:(lia) N0) as Rs.
   replace (p-S n)%nat with t by lia. split.
   + unfold halted. replace (p-S n)%nat with t by lia. replace (r+t)%nat with q by lia.
     split;[lia|]. split;[exact C|]. split;[exact N0|]. split;[unfold label;lia|]. split;[exact Rs|].
     apply child_shift;lia.
   + replace (r+t)%nat with q by lia. exact (low_descent q a b G (S n) ltac:(lia) ltac:(lia) F ltac:(fold T;lia)).
 - pose proof (clock_left _ _ _ _ _ _ D (proj1 C) A) as [J Left].
   destruct (land_narrow p h x t (S n) (S q) T D Good (proj1 C) ltac:(lia) (conj A Cap)) as (w & Hit).
   destruct (low_mark q n a b G w ltac:(lia) ltac:(lia) (conj (I A) B) F Hit)
      as (i & j & R & E & Pay & Run). fold T in E,Pay.
   assert (C1:track p x (S t) n (lowAim (S q) i (nextG n))).
   { rewrite E. exact (track_next _ _ _ _ _ C). }
   assert (F1:(6<=nextG n)%N) by (unfold nextG;pose proof (LpN_ge5 n ltac:(lia));lia).
   pose proof (IH (S t) (S q) i j (nextG n) C1 ltac:(lia) ltac:(lia)
      ltac:(rewrite E,(scaleS (S (S q)));pose proof (scale_pos (S n));lia) (proj2 R) F1 (fun _=>proj1 R)) as Z.
   cbv zeta in Z. rewrite E,Pay in Z.
   destruct (seek n (4*T-2*scale (S n)) (label a b+3*T)) as [[u Y] v].
   destruct Z as [Cert Path]. split;[exact Cert|].
   intros l rr. exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ (Run l rr)) (Path l rr)).
Qed.

(* the label a full word will have when it has run down to the lower head digit *)
Definition fullLabel M w (c:N) := 6+3*(Z.of_N (idx w)+Z.of_N (LpN M)+1)+Z.of_N c.
Definition fullAt w c G n l rr :=
 cfgR l (N.to_nat c) (reg true w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN n)) rr).
Lemma wrap_now p M w G c n : (2<=M<=2*p)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 aim w G< -marginSize p ->
 exists a b g,(2<=a<=LpN M)%N /\ (6<=g)%N /\ lowAim (M-1) a g=aim w G+scale (S M) /\ label a b=fullLabel M w c /\
 forall l rr,fullAt w c G n l rr -[tm]->* pos (M-1) a b g n l rr.
Proof.
 intros Big K L I H Neg. unfold marginSize in Neg.
 destruct (switch_run M w G ltac:(lia) K L I H ltac:(lia)) as (D & U & _ & Jump).
 destruct (top_ok M ltac:(lia)) as (Kw & Lw & X & Iw).
 destruct M as [|q];[lia|]. replace (S q-1)%nat with q in * by lia.
 destruct (low_word q _ Kw Lw Iw) as (Bd & Reg & V).
 exists (idx (topWord (S q))+1)%N,(3*lowering (S q) w+c)%N,(G-debit (S q) w)%N.
 split;[exact Bd|]. split;[lia|]. split;[|split].
 - unfold lowAim. rewrite <-U. unfold aim. lia.
 - unfold label,fullLabel,lowering. rewrite X. pose proof (LpN_pos (S q)). lia.
 - intros l rr. unfold fullAt,pos. rewrite Reg.
   replace (N.to_nat (3*lowering (S q) w+c)) with (3*N.to_nat (lowering (S q) w)+N.to_nat c)%nat by lia.
   apply Jump.
Qed.
Theorem wrap p h x r :
 digits p h x -> (0<=x -> good p h x) -> (2<=h<r /\ r<=p)%nat -> 15*(x+scale (S r))<8*scale p ->
 forall n t M w G c,
 track p x t n (aim w G) -> M=(r+t)%nat -> (h<n)%nat -> aim w G<scale (S M) ->
 okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 exists t1 n1 a b g,let q:=(r-1+t1)%nat in let T1:=lowAim q a g in
 track p (x+scale (S r)) t1 n1 T1 /\ (h<n1)%nat /\ T1<scale (S (S q)) /\ (2<=a<=LpN (S q))%N /\ (6<=g)%N /\
 seek n (aim w G+scale (S M)) (fullLabel M w c)=seek n1 T1 (label a b) /\
 forall l rr,fullAt w c G n l rr -[tm]->* pos q a b g n1 l rr.
Proof.
 intros D Good R0 Top. pose proof (proj1 D) as Size.
 induction n as [|n IH];intros t M w G c C E H Cap K L I F;[lia|].
 pose proof (proj1 (proj1 C)) as Sum.
 destruct (Z_lt_ge_dec (aim w G) 0) as [Neg|Pos].
 - pose proof (far_enough _ _ _ _ _ _ D (proj1 C) ltac:(lia) Neg) as N0.
   destruct (wrap_now p M w G c (S n) ltac:(lia) K L I F N0) as (a & b & g & A & Hg & V & Lb & Run).
   exists t,(S n),a,b,g. cbv zeta. replace (r-1+t)%nat with (M-1)%nat by lia. replace (S (M-1)) with M by lia.
   rewrite V,Lb. split.
   + pose proof (track_shift _ _ _ _ _ _ C Top) as Z. rewrite <-scale_add in Z.
     replace (t+S r)%nat with (S M) in Z by lia. exact Z.
   + split;[exact H|]. split;[lia|]. split;[exact A|]. split;[exact Hg|]. split;[reflexivity|exact Run].
 - assert (A:0<=aim w G) by lia.
   pose proof (clock_left _ _ _ _ _ _ D (proj1 C) A) as [_ Left].
   assert (Big:(2<=M)%nat) by lia.
   destruct (land_narrow p h x t (S n) M _ D Good (proj1 C) ltac:(lia) (conj A Cap)) as [Z Hit].
   destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & V).
   pose proof (LpN_ge5 n ltac:(lia)) as L5.
   assert (Y:aim Z (nextG n)=4*aim w G-2*scale (S n)).
   { unfold nextG,aim in *. unfold scale. pose proof (pow4_L n). lia. }
   assert (Run:forall l rr,exists c1,(N.of_nat c1+cellsW Z=c+cellsW w+G+4)%N /\
     fullAt w c G (S n) l rr -[tm]->+ fullAt Z (N.of_nat c1) (nextG n) n l rr).
   { intros l rr. destruct (mark M true w Z G (N.to_nat (6*LpN n)) l (N.to_nat c) (trainR (map N.to_nat (dtsN n)) rr)
        K L Big I F ltac:(lia) Hit) as (c1 & Price & Step).
     exists c1. rewrite N2Nat.id in Price. split;[exact Price|].
     unfold fullAt,nextG. rewrite Nat2N.id. cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq.
     replace (N.to_nat (6*LpN n)-4)%nat with (N.to_nat (6*LpN n-4)) in Step by lia. exact Step. }
   destruct (Run 0inf 0inf) as (c1 & Price & _).
   assert (Lb:fullLabel (S M) Z (N.of_nat c1)=fullLabel M w c+3*(aim w G+scale (S M))).
   { pose proof (idx3 w (okG_fex w K)) as X1. pose proof (idx3 Z (okG_fex Z Ok)) as X2. rewrite L in X1. rewrite Lz in X2.
     pose proof (pow4_L M) as P1. pose proof (pow4_L (S M)) as P2. fold (scale (S M)) in P1. fold (scale (S (S M))) in P2.
     rewrite scaleS in P2. rewrite LpN_S in *. unfold aim in V |- *. unfold fullLabel. rewrite LpN_S. lia. }
   assert (C1:track p x (S t) n (aim Z (nextG n))) by (rewrite Y;exact (track_next _ _ _ _ _ C)).
   destruct (IH (S t) (S M) Z (nextG n) (N.of_nat c1) C1 ltac:(lia) ltac:(lia)
     ltac:(rewrite Y,(scaleS (S M));pose proof (scale_pos (S n));lia) Ok Lz Iz ltac:(unfold nextG;lia))
     as (t1 & n1 & a & b & g & Tr & Hn & Cp & Ha & Hg & Sk & Path).
   exists t1,n1,a,b,g. cbv zeta in *. split;[exact Tr|]. split;[exact Hn|]. split;[exact Cp|]. split;[exact Ha|]. split;[exact Hg|]. split.
   + rewrite <-Sk. cbn [seek]. rewrite (proj2 (Z.ltb_ge _ 0)) by (pose proof (scale_pos (S M));lia).
     rewrite Y,Lb,(scaleS (S M)). f_equal. ring.
   + intros l rr. destruct (Run l rr) as (c2 & P2 & S2). replace c2 with c1 in S2 by lia.
     exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ S2) (Path l rr)).
Qed.

(* from one dropped marker to the next: size r -> r-1, seed s -> s + 2 4^(r+1) *)
Theorem next_drop p h s r n T v0 :
 (forall c,digits p h (s+c*scale (S r)) /\ (0<=s+c*scale (S r) -> good p h (s+c*scale (S r)))) ->
 (2<=h /\ S h<r<=p)%nat -> halted p h s r n T v0 -> 15*(s+2*scale (S r))<8*scale p ->
 let q:=(r+(p-n))%nat in
 let '(u,Y,v):=seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) in
 halted p h (s+2*scale (S r)) (r-1) u Y v /\
 forall l rr,freshAt q n T v0 l rr -[tm]->* freshAt (r-1+(p-u)) u Y v (ls l [2%nat;Z.to_nat v0]) rr.
Proof.
 intros Seeds R0 St Top q. unfold halted in St. cbv zeta in St. fold q in St.
 destruct St as (L & Tr & N0 & V6 & Rs & Aim).
 destruct (child_top q ltac:(unfold q;lia)) as (Ok & Len & Id & Ip & _).
 pose proof (scale_pos (S r)) as Sp.
 destruct (Seeds 1) as [D1 G1]. rewrite Z.mul_1_l in D1,G1.
 destruct (Seeds 2) as [D2 G2].
 assert (T1:track p (s+scale (S r)) (p-n) n (aim (childWord q) (Z.to_N (reserve q T)))).
 { rewrite Aim. pose proof (track_shift _ _ _ _ _ (scale (S r)) Tr ltac:(lia)) as Z. rewrite <-scale_add in Z.
   replace (p-n+S r)%nat with (S q) in Z by (unfold q;lia). exact Z. }
 assert (N1:T<0) by (unfold marginSize in N0;lia).
 destruct (wrap p h (s+scale (S r)) r D1 G1 ltac:(lia) ltac:(lia) n (p-n) q (childWord q) (Z.to_N (reserve q T)) 2 T1 eq_refl
   ltac:(lia) ltac:(rewrite Aim;lia) Ok Len Ip ltac:(lia)) as (t1 & n1 & a & b & g & Tr1 & Hn & Cp & Ha & Hg & Sk & Path).
 cbv zeta in *.
 replace (s+scale (S r)+scale (S r)) with (s+2*scale (S r)) in Tr1 by ring.
 pose proof (seek_low p h (s+2*scale (S r)) (r-1) D2 G2 ltac:(lia) n1 t1 _ a b g Tr1 eq_refl Hn Cp (proj2 Ha) Hg (fun _=>proj1 Ha)) as Z.
 cbv zeta in Z. rewrite <-Sk in Z. rewrite Aim in Z.
 replace (fullLabel q (childWord q) 2) with (6*Z.of_N (LpN q)+2) in Z.
 2:{ unfold fullLabel. rewrite Id. pose proof (LpN_ge5 q ltac:(unfold q;lia)). lia. }
 replace (T+scale (S q)+scale (S q)) with (T+2*scale (S q)) in Z by ring.
 destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u Y] v].
 destruct Z as [Cert Run]. split;[exact Cert|]. intros l rr.
 eapply evstep_trans;[|exact (Run _ rr)].
 unfold freshAt. pose proof (Path (ls l [2%nat;Z.to_nat v0]) rr) as Q. unfold fullAt in Q.
 replace (N.to_nat (Z.to_N (reserve q T))) with (Z.to_nat (reserve q T)) in Q by lia. exact Q.
Qed.
End lin3xu2_seek.

Module lin3xu2_fall.
(* The cascade for every strip index j.
   later j q n T v : from a dropped marker v (register size q, n train markers ahead, value T < 0), j more drops: the markers left and the final state.
   later_run    : the machine does it, any j (induction on j; one step is lin3xu2_seek.next_drop).
   later_closed : the final marker index and value are those of `seek` started from the seed raised by `raise q j` (strip j = strip 0 at a lowered price).
   short_end    : from the last dropped marker the shorter child is built (15 (s + 2 4^(r+1)) >= 8 4^p).
   place_end    : or the register falls as a whole train of its own size (value T <= -(8 LpN q + 6)). *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf
 lin3m3_child lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone
 lin3e20_asc lin3e24_end lin3e24_law lin3e108_end lin3d27_death lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst
 lin3e38_sz lin3e774_residue lin3e774_clock lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill
 lin3e775_finish lin3e775_walk lin3e777_clock lin3e777_path lin3e777_bill lin3xu2_seed lin3xu2_seek.
Local Open Scope Z_scope.
Local Opaque KR.
Fixpoint later (j q n:nat) (T v:Z) : list Z * (nat*nat*Z*Z) :=
 match j with
 | O => ([],(q,n,T,v))
 | S i => let '(u,Y,w):=seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) in
          let '(ws,f):=later i (q-1+(n-u)) u Y w in (v::ws,f)
 end.
Definition leftOf (ws:list Z) : list N := rev (map Z.to_N ws).
Definition allSeeds p h s := forall c r,(h<r)%nat -> digits p h (s+c*scale (S r)) /\ (0<=s+c*scale (S r) -> good p h (s+c*scale (S r))).
Lemma windowed_all P h x s : windowed P h x -> reseed P h x s -> allSeeds P h s.
Proof. intros W R c r H. exact (window_seed P h x _ W (reseed_add P h x s c r R H)). Qed.
Lemma allSeeds_up p h s r : allSeeds p h s -> (S h<r)%nat -> allSeeds p h (s+2*scale (S r)).
Proof.
 intros A H c r' H'. destruct (Nat.le_ge_cases r r') as [L|L].
 - destruct (scale_div (S r) (S r') ltac:(lia)) as [v V]. replace (s+2*scale (S r)+c*scale (S r')) with (s+(2+c*v)*scale (S r)) by (rewrite V;ring).
   apply A;lia.
 - destruct (scale_div (S r') (S r) ltac:(lia)) as [v V]. replace (s+2*scale (S r)+c*scale (S r')) with (s+(2*v+c)*scale (S r')) by (rewrite V;ring).
   apply A;lia.
Qed.

Theorem later_run p h : (2<=h)%nat -> forall j r s n T v,
 allSeeds p h s -> (h+j<r<=p)%nat -> halted p h s r n T v -> 15*(s+raise r j)<8*scale p ->
 let '(ws,(q1,u,Y,w)):=later j (r+(p-n)) n T v in
 halted p h (s+raise r j) (r-j) u Y w /\ q1=(r-j+(p-u))%nat /\ (u<=n)%nat /\ length ws=j /\ Forall (fun m=>6<=m) ws /\
 forall l rr,freshAt (r+(p-n)) n T v l rr -[tm]->* freshAt q1 u Y w (ls l (btoks (leftOf ws))) rr.
Proof.
 intro H2. induction j as [|j IH];intros r s n T v Sd R0 St Top.
 - cbn [later raise]. rewrite Z.add_0_r,Nat.sub_0_r. split;[exact St|]. split;[reflexivity|]. split;[lia|]. split;[reflexivity|].
   split;[constructor|]. intros l rr. apply evstep_refl.
 - cbn [later]. cbn [raise] in Top |- *. pose proof (raise_nonneg j (r-1)) as Rn.
   pose proof (next_drop p h s r n T v (fun c=>Sd c r ltac:(lia)) ltac:(lia) St ltac:(lia)) as Z.
   cbv zeta in Z. set (q:=(r+(p-n))%nat) in *.
   pose proof (seek_le n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as Le.
   destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u0 Y0] w0]. cbn [fst] in Le.
   destruct Z as [St1 Run1].
   assert (V6:6<=v) by (unfold halted in St;tauto).
   assert (Bn:(n<=p)%nat) by (unfold halted in St;lia).
   specialize (IH (r-1)%nat (s+2*scale (S r)) u0 Y0 w0 (allSeeds_up p h s r Sd ltac:(lia)) ltac:(lia) St1 ltac:(lia)).
   replace (q-1+(n-u0))%nat with (r-1+(p-u0))%nat by (unfold q;lia).
   destruct (later j (r-1+(p-u0)) u0 Y0 w0) as [ws [[[q1 u] Y] w]].
   destruct IH as (St2 & Q1 & Lu & Len & All & Run2).
   replace (s+(2*scale (S r)+raise (r-1) j)) with (s+2*scale (S r)+raise (r-1) j) by ring.
   replace (r-S j)%nat with (r-1-j)%nat by lia.
   split;[exact St2|]. split;[exact Q1|]. split;[lia|]. split;[cbn [length];lia|]. split;[constructor;assumption|].
   intros l rr. eapply evstep_trans;[apply Run1|].
   unfold leftOf in *. cbn [map rev]. rewrite btoks_app,ls_app3.
   replace (ls l (btoks [Z.to_N v])) with (ls l [2%nat;Z.to_nat v]) by (cbn [btoks flat_map app];do 3 f_equal;lia).
   apply Run2.
Qed.

Lemma seek_stop n : forall T v,let '(u,Y,_):=seek n T v in u=O \/ Y<0.
Proof. induction n as [|n IH];intros T v;cbn [seek];[left;reflexivity|]. destruct (Z.ltb_spec T 0);[right;assumption|apply IH]. Qed.
Lemma seek_again u Y w : u=O \/ Y<0 -> fst (seek u Y w)=(u,Y).
Proof. intros [E|N];[subst u;reflexivity|]. destruct u;cbn [seek];[reflexivity|]. rewrite (proj2 (Z.ltb_lt _ _) N). reflexivity. Qed.
Theorem later_closed j : forall q n T v,(j<=q)%nat -> n=O \/ T<0 ->
 let '(ws,(q1,u,Y,w)):=later j q n T v in
 (u,Y)=fst (seek n (T+raise q j) 0) /\ q1=(q-j+(n-u))%nat.
Proof.
 induction j as [|j IH];intros q n T v J Neg.
 - cbn [later raise]. rewrite Z.add_0_r,(seek_again _ _ _ Neg). split;[reflexivity|lia].
 - cbn [later raise].
   pose proof (seek_shift (raise (q-1) j) (raise_nonneg _ _) n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) 0) as Sh.
   pose proof (seek_stop n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as St.
   pose proof (seek_le n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as Le.
   destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u0 Y0] w0]. cbn [fst] in Le.
   specialize (IH (q-1+(n-u0))%nat u0 Y0 w0 ltac:(lia) St).
   pose proof (seek_le u0 (Y0+raise (q-1+(n-u0)) j) 0) as Lu.
   destruct (later j (q-1+(n-u0)) u0 Y0 w0) as [ws [[[q1 u] Y] w]].
   destruct IH as [E Q]. rewrite <-E in Lu. cbn [fst] in Lu. split;[|(clear - J Le Lu Q;lia)].
   rewrite E. rewrite (raise_scale (n-u0) j (q-1)) by lia.
   rewrite Z.mul_1_r in Sh. rewrite Z.add_assoc,Sh. reflexivity.
Qed.

(* the last marker: the shorter child *)
Definition shortEnd q n T v := exists i m,bill q n T true (T+scale (S q)) i m /\
 forall g l rr,(4100<=g)%N -> freshAt q n T v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Theorem short_end p h s r n T v :
 (2<=h)%nat -> allSeeds p h s -> (h<r<=p)%nat -> halted p h s r n T v -> 8*scale p<=15*(s+2*scale (S r)) ->
 shortEnd (r+(p-n)) n T v.
Proof.
 intros H2 Sd R0 St Slope. set (q:=(r+(p-n))%nat). unfold halted in St. cbv zeta in St. fold q in St.
 destruct St as (L & Tr & N0 & V6 & Rs & A).
 pose proof (scale_pos (S r)) as Sr. pose proof (scale_pos n) as Sn. pose proof (scale_pos p) as Sp.
 destruct (Sd 0 r ltac:(lia)) as [D0 G0]. rewrite Z.mul_0_l,Z.add_0_r in D0,G0.
 destruct (Sd 1 r ltac:(lia)) as [D1 G1]. rewrite Z.mul_1_l in D1,G1.
 destruct (Sd 2 r ltac:(lia)) as [_ G2]. specialize (G2 ltac:(lia)).
 assert (Size:(4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N).
 { destruct D0 as (_ & d0 & z0 & _ & _ & _ & M). apply N2Z.inj_le. rewrite p4_NZ. unfold marginSize,scale in M. lia. }
 destruct (child_top q ltac:(unfold q;lia)) as (Ok & Len & _ & Id & _).
 assert (N1:T<0) by (unfold marginSize in N0;lia).
 set (g0:=Z.to_N (reserve q T)) in *.
 assert (Eg:Z.to_nat (reserve q T)=N.to_nat g0) by (unfold g0;lia).
 assert (B:Z.of_nat 2+Z.of_N (cellsW (childWord q))+Z.of_N g0= -T-2*Z.of_nat q-6).
 { change (cellsW (childWord q)) with (kapG 3 q). unfold g0. rewrite Z2N.id by lia. unfold reserve. lia. }
 assert (Up:scale (p-n)*scale (S r)=scale (S q)) by (rewrite <-scale_add;f_equal;unfold q;lia).
 destruct (Z_le_gt_dec (8*scale p) (15*(s+scale (S r)))) as [Hi|Lo].
 - pose proof (proj1 (track_slope _ _ _ _ _ (scale (S r)) Tr) Hi) as Sl. rewrite Up in Sl.
   assert (Sh:shiftable p h s r) by (split;[lia|exact (conj D0 (conj G0 (G1 ltac:(lia))))]).
   destruct (lower_narrow p h s r (p-n) n q T Sh (proj1 Tr)
     eq_refl ltac:(lia) Sl N1) as [Pos Cl].
   destruct (finish_child p h q n T true (T+scale (S q)) (childWord q) g0 2 v ltac:(clear - H2 L;lia) Size ltac:(unfold q;(clear - H2 R0 Rs q;lia))
     ltac:(unfold q;(clear - L R0 Rs q;lia)) Ok Len Id ltac:(unfold g0;(clear - Rs q;lia)) A Pos Cl ltac:(change (hdd true) with O;(clear - B Rs g0 q;lia))) as (i & m & Cost & Path).
   exists i,m. split;[exact Cost|]. intros g l rr U. unfold freshAt. rewrite Eg. exact (Path g l rr U).
 - pose proof (track_shift _ _ _ _ _ (scale (S r)) Tr ltac:(clear - Lo;lia)) as Tr1. rewrite Up in Tr1.
   pose proof (proj1 (track_slope _ _ _ _ _ (scale (S r)) Tr1) ltac:(lia)) as Sl. rewrite Up in Sl.
   assert (G3:good p h (s+scale (S r)+scale (S r))) by (replace (s+scale (S r)+scale (S r)) with (s+2*scale (S r)) by ring;exact G2).
   assert (Sh:shiftable p h (s+scale (S r)) r) by (split;[lia|exact (conj D1 (conj G1 G3))]).
   assert (J:through h q n (childWord q) g0).
   { refine (run_short p h _ r Sh n (p-n) q (childWord q) g0 _ eq_refl ltac:(clear - L;lia) Ok Len Id
       ltac:(unfold g0;(clear - Rs q;lia)) _ _).
     - rewrite A. exact (proj1 Tr1).
     - rewrite A. exact Sl.
     - rewrite A. lia. }
   destruct (finish_switch p h q n T _ (childWord q) g0 2 v ltac:(clear - H2 L;lia) Size ltac:(unfold q;(clear - H2 R0 Rs q;lia)) ltac:(unfold q;(clear - L R0 Rs q;lia))
     ltac:(unfold g0;(clear - Rs q;lia)) A J B) as (i & m & Cost & Path).
   exists i,m. split;[exact Cost|]. intros g l rr U. unfold freshAt. rewrite Eg. exact (Path g l rr U).
Qed.
Lemma short_cost P q n T i m :
 (q+n<=2*P)%nat -> bill q n T true (T+scale (S q)) i m ->
 shortCost q n T<=256*scale P*scale P+18*Z.of_nat P+40.
Proof.
 intros J (I & _ & V). fold (shortE q n T) in V. unfold shortCost. cbv zeta.
 replace (q+n+3)%nat with (S (q+n+2)) in * by lia.
 pose proof (pow4_L (S (q+n+2))) as L. fold (scale (S (S (q+n+2)))) in L.
 assert (B:scale (S (S (q+n+2)))<=scale (4+(P+P))) by (unfold scale;apply Z.pow_le_mono_r;lia).
 rewrite !scale_add in B. change (scale 4) with 256 in B.
 rewrite psiE_gen. pose proof (kapG_le 1 (q+n+2)). pose proof (proj1 (cOv_spec (S (q+n+2)))).
 unfold psi in V. nia.
Qed.

(* the last marker: the register falls as a train of its own size q in front of the n old markers *)
Theorem place_end p q n T v l Bs g R :
 (1<=q<=2*p)%nat -> (1<=n)%nat -> T< -marginSize p -> T+8*Z.of_N (LpN q)+6<=0 -> 6<=v -> ge2 Bs ->
 freshAt q n T v (ls l (btoks Bs)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf) -[tm]->+
 Walk l (Z.to_N v::Bs) (N.of_nat (6*Lp q+2)) (trRuns (dtr q) (endRuns (Z.to_N (-T-8*Z.of_N (LpN q)-6)) (runsA n (Some g) R))).
Proof.
 intros Q N1 M Fall V6 HB. pose proof (reserve_big p q T ltac:(lia) M) as Rs.
 set (Rt:=runsA n (Some g) R).
 assert (E:End24 (Z.to_N v::Bs) (q-1) (freshN q) 2 (Z.to_N (reserve q T)) (den Rt 0inf) (Z.to_N v::Bs) (N.of_nat (6*Lp q+2))
    (trRuns (dtr q) (endRuns (Z.to_N (-T-8*Z.of_N (LpN q)-6)) Rt))).
 { pose proof (UKg_gen q ltac:(lia)) as K. unfold UKg in K. change (lin3e9_inv.kap q) with (kapG 3 q) in K.
   pose proof (kapG_le 3 q) as K3. unfold reserve in Rs |- *.
   assert (KD:0<=Uout q+Kd q) by (rewrite K;pose proof (LpN_lin q);lia).
   refine (E_free (Z.to_N v::Bs) q (-T-2*Z.of_nat q-Z.of_N (kapG 3 q)-8-Uout q) (Z.to_N (-T-2*Z.of_nat q-Z.of_N (kapG 3 q)-8)) _ Rt ltac:(lia) _ _ _);lia. }
 destruct (end24_run l _ _ _ _ _ _ _ _ _ E ltac:(constructor;[lia|exact HB])) as (Run & _ & _).
 unfold Arr in Run. unfold freshAt.
 change (btoks (Z.to_N v::Bs)) with ([2%nat;N.to_nat (Z.to_N v)]++btoks Bs) in Run. rewrite ls_app3 in Run.
 replace (S (q-1)) with q in Run by lia. replace (N.to_nat (Z.to_N v)) with (Z.to_nat v) in Run by lia.
 replace (N.to_nat (Z.to_N (reserve q T))) with (Z.to_nat (reserve q T)) in Run by lia.
 replace (N.to_nat (freshN q)) with (2*Lp q-2)%nat in Run by (pose proof (fresh_block q);lia). rewrite child_entry in Run by lia.
 unfold Rt in Run at 1. rewrite denA_some in Run by lia. exact Run.
Qed.
End lin3xu2_fall.

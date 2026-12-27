From L3 Require Import b2_to_e25_far2 d28_to_d44_partial d31_to_e16_pi d40_to_r20_jumpc e110_to_h08_path e115_to_e362_gate e12_to_e17_bval
 e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e229_to_e549_four e232_to_e493_land e239_to_e506_start e26_to_e485_digits e27_to_e28_merge
 e30_to_e40_chk e33_to_e115_p10 e343_to_e695_law e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e448_to_f23_slots e774_to_xu8_good e775_law_to_law
 e775_to_w45_switch e775_to_xu2_fall e83_to_e89_tokj e84_to_zq_form e89_to_e701_range f14_to_v04_gain m1_to_m2_reent.
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv.
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3d28_dd lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e774_tail lin3e35_kap lin3e212_merge lin3e213_train lin3e93_sweep.
Import lin3e525_tick lin3e774_residue lin3e774_clock lin3e774_tail lin3e775_seed lin3e35_hcr lin3e772_index lin3e38_sz lin3e35_kap lin3e35_wok
 lin3e212_merge lin3e213_pair lin3e221_blocks lin3e92_inv lin3e448_cross lin3e701_range lin3e775_base lin3e775_drop lin3e775_bill lin3e775_walk
 lin3e775_budget lin3e17_ret lin3d40_bridge lin3e37_lean lin3e223_place lin3e223_token lin3e216_room lin3e213_train lin3e17_law lin3e35_cst
 lin3e83_law lin3v04_base lin3v04_short lin3e774_switch lin3e777_bill lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR lin3e570_row.rowIn.
Local Notation scale := lin3e774_residue.scale.
Local Notation reserve := lin3e775_drop.reserve.
Definition shortMergeWX ka i t :=
 let P:=PK ka in let sc:=shortCost P P (lowStart P (remT ka i (2+t))) in
 forall l w R, (4100<=w)%nat -> 256*scale P*scale P+18*Z.of_nat P+44<=Z.of_nat w -> exists g Rt,
  (L6K ka<=g)%N /\ Z.of_N g mod 4=0 /\ Z.of_N g<=8192*(scale P*scale P) /\
  8192*(scale P*scale P)<=2*p4 (upperP ka) /\
  sc mod 4=0 /\ 0<=sc<=256*(scale P*scale P)+18*Z.of_nat P+40 /\
  den Rt 0inf=WOv (2*PK ka+3) *> [S0]^^(Z.to_nat (Z.of_nat w-4-sc)) *> den R 0inf /\
  before_merge ka i t w l (den R 0inf) -[tm]->+
   walkS l (blocks ka i (S t)) (g+2)%N (den Rt 0inf).
Lemma short_token_small2 n T : RegSz n -> 0<=T+2*scale (S n) ->
 shortToken n n T<=8192*(scale n*scale n).
Proof.
 intros HR Y0. unfold shortToken,shortE,evenValue,afterValue. change (hdd true) with O.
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
 pose proof (qK_closed (n-1)) as Eq.
 replace (S (S (n-1))) with (S n) in Eq by lia. fold (scale (S n)) in Eq.
 rewrite (scaleS n) in Eq,Y0. rewrite (scaleS n).
 revert EcK EL EB E2 Eq Y0.
 generalize (cK n) (Z.of_N (LpN n)) (scale (n+n-2)) (Z.of_N (qK (n-1))) (scale n).
 intros cK L s2 qk X EcK EL EB E2 Eq Y0.
 assert (H1:X*(3*L)=X*(4*X-1)) by (rewrite EL;reflexivity).
 assert (X0:0<=X) by lia.
 assert (H2:X*(-8*X)<=X*T) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 lia.
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
Theorem base_switchWX ka i t :
 (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 421*4^Z.of_nat (PK ka)<15*deficit ka i (2+t)<=472*4^Z.of_nat (PK ka) ->
 shortMergeWX ka i t.
Proof.
 intros K V Data [Lo Hi] l w R0 W4 Wc.
 pose proof (base_contact ka i t K Data) as C. cbv zeta in C.
 pose proof (remT_resH ka K i (2+t) ltac:(lia) V) as Mod.
 pose proof (tok_div3 ka K i (2+t) ltac:(clear;lia) (valOKh_exp ka K i (2+t) V)) as Tok.
 destruct Data as (Y0 & S1 & U & D).
 pose proof (regP ka K) as R.
 pose proof (lin3e39_sz.chP ka K) as Ch.
 pose proof (lin3f14_gap.scale_four ka K) as M4.
 set (P:=PK ka) in *. set (x:=remT ka i (2+t)) in *. set (h:=hK ka) in *.
 set (a:=exS P (Z.to_N x)) in *. set (b:=exN P (Z.to_N x)) in *.
 set (G:=(sixGap P-4)%N) in *.
 change (421*scale P<15*chargeAt P x) in Lo. change (15*chargeAt P x<=472*scale P) in Hi.
 set (T:=lowStart P x) in *.
 pose proof (scale_pos P) as Xp. pose proof (proj1 R) as Big.
 pose proof (n_A P R) as NA. fold (scale P) in NA.
 assert (Neg:T<0) by (unfold T,lowStart;(clear - Big Lo NA P h x;lia)).
 assert (J:Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N 4) by (change (Z.of_N 4) with 4;(clear - D P a h x;lia)).
 assert (HG:(6<=G)%N) by exact (proj1 (proj2 C)).
 assert (E1:lowAim P a G=T).
 { unfold lowAim,T,lowStart,scale,chargeAt. rewrite (low_correction P ltac:(clear - Big P;lia)),(proj1 (proj2 R)).
   pose proof (KR_R _ R) as EK. pose proof (pow4_L P) as L. rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by (clear - Big P; lia).
   pose proof (LpN_lin P) as LB. unfold G,sixGap in *. rewrite lin3e0_fastphi.LpF_eq in *. (clear - EK HG J L P a h x; lia). }
 assert (E2:label a b=KR P-3*x+6) by (unfold label;(clear - G HG P U a b h x;lia)).
 destruct (base_seed ka x 24 K Mod) as [Dg _]. fold P h in Dg.
 change (24*scale P-chargeAt P x) with T in Dg.
 pose proof (far_enough _ _ _ _ _ _ Dg (first_clock P T ltac:((clear - Big NA Neg P T h x; lia)))
     ltac:(pose proof (proj1 Dg);(clear - Big H P h x; lia)) Neg) as Far.
 pose proof (kapG_le 3 P) as Kp.
 assert (Res:6<=reserve P T) by (unfold reserve;unfold marginSize in Far;(clear - Big Far Kp P T h x; lia)).
 pose proof (low_descent P a b G P ltac:(clear - Big P;lia) S1 HG ltac:(rewrite E1;(clear - P Res T;lia))) as Drop.
 rewrite E1,E2 in Drop.
 set (v:=KR P-3*x+6) in *.
 assert (Ev:v=tokJ ka i (2+t)) by (unfold v;fold P x in Tok;(clear - G HG P Tok h x;lia)).
 assert (V6:6<=v) by (unfold v;(clear - G HG J P U Y0 a b h x;lia)).
 set (Y:=T+scale (S P)).
 assert (EY:Y=28*scale P-chargeAt P x) by (unfold Y,T,lowStart;rewrite scaleS;lia).
 destruct (base_seed ka x 28 K Mod) as [D28 _]. fold P h in D28. rewrite <-EY in D28.
 set (Y2:=Y+scale (S P)).
 assert (EY2:Y2=32*scale P-chargeAt P x) by (unfold Y2;rewrite EY,scaleS;(clear - P x;lia)).
 destruct (base_seed ka x 32 K Mod) as [_ G32]. fold P h in G32. rewrite <-EY2 in G32.
 assert (Y2p:0<=Y2) by (clear - Big EY2 Hi NA P Y2 h x;lia).
 destruct (G32 Y2p) as (_ & _ & Sl & _ & En).
 pose proof Sl as (Hh & H3 & Size & _).
 destruct (child_top P ltac:(clear - Big P;lia)) as (Ok & Len & _ & Id & _).
 set (g0:=Z.to_N (reserve P T)) in *.
 assert (Sh:aim (childWord P) g0=Y) by (apply child_shift;unfold g0;(first [clear - Big G HG P Res T h x; lia | clear - Big P; lia | clear - G HG P Res T h x; lia | lia])).
 assert (Jt:through h P P (childWord P) g0).
 { pose proof (lin3w45_switch.switch_firstE P h (childWord P) g0) as SF. cbv zeta in SF. rewrite Sh in SF. fold Y2 in SF.
   assert (HP:(h<P)%nat) by (clear - Big H3 P Res T h x;lia). assert (P3:(3<=P)%nat) by (clear - Big P;lia).
   assert (F1:15*Y<8*scale P) by (clear - Big EY Lo NA P Res T Y h x; lia). assert (F2:Y<0) by (clear - Big EY Lo NA P Res T Y h x; lia). assert (F3:(6<=g0)%N) by (unfold g0;(clear - G HG P Res T h x; lia)).
   assert (F4:8*scale P<=15*Y2) by (clear - EY2 G HG Hi P Res T Y2 h x; lia).
   refine (SF D28 Hh HP P3 F1 F2 Ok Len Id F3 Y2p Sl En F4 _).
   unfold Y2 in *. rewrite (scaleS P) in *. (clear - Big EY2 Lo NA P Res T Y h x; lia). }
 assert (B:Z.of_nat 2+Z.of_N (cellsW (childWord P))+Z.of_N g0= -T-2*Z.of_nat P-6).
 { change (cellsW (childWord P)) with (kapG 3 P). unfold g0. rewrite Z2N.id by (clear - P Res T;lia).
   unfold reserve. clear - P T;lia. }
 destruct (finish_switch P h P P T Y (childWord P) g0 2 v ltac:((clear - Big H3 Hh P Res T h x; lia)) Size ltac:((clear - Big P; lia)) ltac:((clear - P; lia))
    ltac:(unfold g0;(clear - G HG P Res T h x; lia)) Sh Jt B) as (ii & m & Cost & Path).
 pose proof (small_cost P P P T ii m ltac:(clear - P;lia) Cost) as Small.
 pose proof (short_token_large P T R Neg) as Tk.
 assert (Up:4096*(scale P*scale P)<=p4 (upperP ka)).
 { pose proof (compare_p4 (S (S (sizeM ka))) (upperP ka)
     ltac:(rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;(clear - Big P Res T h x; lia))) as L2.
   rewrite !fourS in L2. rewrite (p4_eq (sizeM ka)) in L2. unfold sizeM,PEof in L2. fold P in L2.
   replace (Z.of_nat (2*P+4)) with (Z.of_nat P+Z.of_nat P+4) in L2 by (clear - P;lia).
   rewrite !Z.pow_add_r in L2 by (first [clear - Big P Res T h x; lia | clear; lia | clear - Big P; lia | lia]). change (4^4) with 256 in L2. fold (scale P) in L2. clear - L2 P;lia. }
 set (g:=N.of_nat w).
 assert (Hg:(4100<=g)%N) by (unfold g;lia).
 assert (Room:shortCost P P T<=Z.of_N g-4) by (unfold g;rewrite nat_N_Z;(clear - G HG P Res Small T Wc h x; lia)).
 destruct (short_walk P P T v ii m g (blocks ka i t) l R0 Cost Hg V6 Room) as [Tok5 Walk0].
 assert (Y2b:0<=T+2*scale (S P)) by (unfold Y2,Y in Y2p;(clear - P T Y2p;lia)).
 pose proof (short_token_small2 P T R Y2b) as TkU.
 assert (T4:T mod 4=0).
 { unfold T,lowStart,chargeAt.
   replace (24*scale P-(12*Z.of_nat P+16+4*x)) with ((6*scale P-3*Z.of_nat P-4-x)*4) by (clear - P x;lia).
   apply Z.mod_mul. clear;lia. }
 pose proof (lin3v04_res.short_token_res P T ltac:(clear - Big P;lia) T4) as TkR.
 destruct (lin3v08_short.short_even_pos P T R Neg) as (SE0 & SE4).
 pose proof (lin3v08_short.short_cost_form P T Ch) as SCF.
 assert (Md:exists z,Z.of_nat P=4*z).
 { apply Nat.mod_divide in M4;[|(clear;lia)]. destruct M4 as [z E]. exists (Z.of_nat z). unfold P. (clear - E G HG P Res T h x; lia). }
 set (tk:=shortToken P P T) in *. set (sc:=shortCost P P T) in *.
 assert (Sc4:sc mod 4=0).
 { destruct Md as [z Md]. rewrite SCF.
   pose proof (Z.div_mod (shortE P P T) 4 ltac:(clear;lia)) as D4. rewrite SE4 in D4.
   replace (shortE P P T+6*Z.of_nat P+12) with ((shortE P P T/4+6*z+3)*4) by (clear - D4 G HG Md P Res T h x; lia).
   apply Z.mod_mul. clear;lia. }
 assert (Sc0:0<=sc) by (clear - Big P Res SCF SE0 Sc4 T h sc x; lia).
 exists (Z.to_N tk-2)%N.
 exists (sRuns (WOv (P+P+3))++(S0,Z.to_N (Z.of_N g-4-sc))::R0).
 split.
 { pose proof (L_A P R) as EL. fold (scale P) in EL. rewrite lin3e0_fastphi.LpF_eq. (clear - B Big EL EY EY2 G HG Hi Len P Res SCF SE4 Sc4 T T4 Tk TkR Tok5 Y Y2 g0 h sc tk x; lia). }
 split.
 { pose proof (Z.div_mod tk 4 ltac:(clear;lia)) as D4. rewrite TkR in D4.
   replace (Z.of_N (Z.to_N tk-2)) with ((tk/4)*4) by (clear - Big G HG Len NA P Res SCF SE4 Sc4 T Tk TkR Tok5 h sc tk x; lia). apply Z.mod_mul. clear;lia. }
 split;[(clear - B Big EY EY2 G HG Hi Len P Res SCF SE4 Sc4 T T4 TkR TkU Tok5 Y Y2 g0 h sc tk x; lia)|]. split;[(clear - G HG Len P Res SCF SE4 Sc4 T Up h sc x; lia)|]. split;[exact Sc4|]. split;[(clear - P Sc0 Small sc;lia)|].
 split.
 { rewrite sRuns_den,den_cons1. replace (2*P+3)%nat with (P+P+3)%nat by (clear - P;lia).
   unfold g. rewrite nat_N_Z,Z_N_nat. reflexivity. }
 unfold before_merge. fold P x a b.
 specialize (Drop (ls l (btoks (blocks ka i t))) (Dd *> [S0]^^(N.to_nat g) *> den R0 0inf)).
 specialize (Path g (ls l (btoks (blocks ka i t))) (den R0 0inf) Hg).
 rewrite more_block,<-Ev.
 replace (Z.to_N tk-2+2)%N with (Z.to_N tk) by (clear - B Big EY EY2 G HG Hi Len NA P Res SCF SE4 Sc4 T T4 Tk TkR Tok5 Y Y2 g0 h sc tk x; lia).
 refine (evstep_progress_trans _ _ _ _ _ (progress_trans _ _ _ _ _ Walk0)).
 - unfold pos in Drop. unfold Arr,trainS.
   unfold G,sixGap in Drop. rewrite lin3e0_fastphi.LpF_eq in Drop. exact Drop.
 - unfold freshAt. replace (Z.to_nat (reserve P T)) with (N.to_nat g0) by (unfold g0;(clear - P T;lia)).
   exact Path.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.

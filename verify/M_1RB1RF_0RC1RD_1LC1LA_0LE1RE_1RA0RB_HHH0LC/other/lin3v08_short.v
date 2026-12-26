From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3d28_dd lin3d40_bridge lin3e0_fastphi lin3e17_law lin3e17_ret lin3e20_asc lin3e20_zone lin3e212_merge lin3e213_pair lin3e213_train lin3e216_room lin3e221_blocks lin3e223_place lin3e223_token lin3e35_cst lin3e35_hcr lin3e35_kap lin3e35_wok lin3e37_lean lin3e38_sz lin3e39_sz lin3e448_cross lin3e525_tick lin3e701_range lin3e772_index lin3e774_clock lin3e774_residue lin3e774_switch lin3e775_base lin3e775_bill lin3e775_budget lin3e775_drop lin3e775_seed lin3e775_walk lin3e83_law lin3e92_inv lin3e93_sweep lin3e9_inv lin3e9_unit lin3f14_gap lin3m2_ahalf lin3r_round lin3r_rules lin3s7_blk lin3v04_base lin3v04_land lin3v04_res lin3v04_short.
From L3 Require Import lin3e17_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3d28_dd lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_ret lin3e20_asc lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR lin3e570_row.rowIn.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e774_switch lin3e775_seed lin3e35_hcr lin3e772_index lin3e38_sz lin3e35_kap lin3v04_land lin3e35_wok lin3e212_merge lin3e213_pair lin3e221_blocks lin3e92_inv lin3e448_cross lin3e701_range lin3e775_base lin3e775_drop lin3e775_bill lin3e775_walk lin3e775_budget lin3e17_ret lin3d40_bridge lin3e37_lean lin3e223_place lin3e223_token lin3e216_room lin3e213_train lin3e17_law lin3e35_cst lin3e83_law lin3v04_base lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation reserve := lin3e775_drop.reserve.
Local Notation ChSz := lin3e39_sz.ChSz.
Lemma short_token_small n T : RegSz n -> 0<=T+scale (S n) ->
 shortToken n n T<=4096*(scale n*scale n).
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
 assert (H2:X*(-4*X)<=X*T) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 lia.
Qed.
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
 lia.
Qed.
Definition shortMergeX ka i t :=
 forall l w R, 2*p4 (upperP ka)<=Z.of_nat w -> exists g sc Rt,
  (L6K ka<=g)%N /\ Z.of_N g mod 4=0 /\ Z.of_N g<=64*p4 (upperP ka) /\
  sc mod 4=0 /\ 0<=sc<=256*(scale (PK ka)*scale (PK ka))+18*Z.of_nat (PK ka)+40 /\
  p4 (upperP ka)<=Z.of_nat w-4-sc /\ 4096*(scale (PK ka)*scale (PK ka))<=p4 (upperP ka) /\
  den Rt 0inf=WOv (2*PK ka+3) *> [S0]^^(Z.to_nat (Z.of_nat w-4-sc)) *> den R 0inf /\
  before_merge ka i t w l (den R 0inf) -[tm]->+
   walkS l (blocks ka i (S t)) (g+2)%N (den Rt 0inf).
Theorem base_shortX ka i t :
 (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 360*4^Z.of_nat (PK ka)<15*deficit ka i (2+t)<=412*4^Z.of_nat (PK ka) ->
 shortMergeX ka i t.
Proof.
 intros K V Data [Lo Hi] l w R0 W.
 pose proof (base_contact ka i t K Data) as C. cbv zeta in C.
 pose proof (remT_resH ka K i (2+t) ltac:(lia) V) as Mod.
 pose proof (tok_div3 ka K i (2+t) ltac:(lia) (valOKh_exp ka K i (2+t) V)) as Tok.
 destruct Data as (Y0 & S1 & U & D).
 pose proof (regP ka K) as R.
 pose proof (lin3e39_sz.chP ka K) as Ch.
 pose proof (lin3f14_gap.scale_four ka K) as M4.
 set (P:=PK ka) in *. set (x:=remT ka i (2+t)) in *. set (h:=hK ka) in *.
 set (a:=exS P (Z.to_N x)) in *. set (b:=exN P (Z.to_N x)) in *.
 set (G:=(sixGap P-4)%N) in *.
 change (360*scale P<15*chargeAt P x) in Lo. change (15*chargeAt P x<=412*scale P) in Hi.
 set (T:=lowStart P x).
 pose proof (scale_pos P) as Xp. pose proof (proj1 R) as Big.
 pose proof (n_A P R) as NA. fold (scale P) in NA.
 assert (Neg:T<0) by (unfold T,lowStart;lia).
 assert (J:Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N 4) by (change (Z.of_N 4) with 4;lia).
 assert (HG:(6<=G)%N) by exact (proj1 (proj2 C)).
 assert (E1:lowAim P a G=T).
 { unfold lowAim,T,lowStart,scale,chargeAt. rewrite (low_correction P ltac:(lia)),(proj1 (proj2 R)).
   pose proof (KR_R _ R) as EK. pose proof (pow4_L P) as L. rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by lia.
   pose proof (LpN_lin P) as LB. unfold G,sixGap in *. rewrite lin3e0_fastphi.LpF_eq in *. lia. }
 assert (E2:label a b=KR P-3*x+6) by (unfold label;lia).
 assert (E3:(a<=LpN (S P))%N).
 { destruct (N.le_gt_cases a (LpN (S P))) as [A|A];[exact A|].
   pose proof (proj2 (bank_comparison P a x 4 R S1 J) ltac:(lia)) as F.
   unfold edgeAt in F. change (Z.of_N 4) with 4 in F. fold (scale P) in F. lia. }
 destruct (base_seed ka x 24 K Mod) as [Dg _]. fold P h in Dg.
 change (24*scale P-chargeAt P x) with T in Dg.
 pose proof (far_enough _ _ _ _ _ _ Dg (first_clock P T ltac:(lia))
     ltac:(pose proof (proj1 Dg);lia) Neg) as Far.
 pose proof (kapG_le 3 P) as Kp.
 assert (Res:6<=reserve P T) by (unfold reserve;unfold marginSize in Far;lia).
 pose proof (low_descent P a b G P ltac:(lia) S1 HG ltac:(rewrite E1;lia)) as Drop.
 rewrite E1,E2 in Drop.
 set (v:=KR P-3*x+6) in *.
 assert (Ev:v=tokJ ka i (2+t)) by (unfold v;fold P x in Tok;lia).
 assert (V6:6<=v) by (unfold v;lia).
 set (Y:=T+scale (S P)).
 assert (EY:Y=28*scale P-chargeAt P x) by (unfold Y,T,lowStart;rewrite scaleS;lia).
 destruct (base_seed ka x 28 K Mod) as [_ Gd]. fold P h in Gd. rewrite <-EY in Gd.
 assert (Y0p:0<=Y) by lia.
 destruct (Gd Y0p) as (Dy & _ & Sl & _ & En).
 pose proof Sl as (Hh & H3 & Size & _).
 assert (Cmp:completeE h P P (Z.to_N Y)).
 { apply (narrow_firstE P h Y P Y0p Sl En);[pose proof (proj1 Dy);lia|lia|lia|].
   unfold Y. unfold marginSize in Far. lia. }
 destruct (child_top P ltac:(lia)) as (Ok & Len & _ & Id & _).
 set (g0:=Z.to_N (reserve P T)) in *.
 assert (Sh:aim (childWord P) g0=Y) by (apply child_shift;unfold g0;lia).
 assert (B:Z.of_nat 2+Z.of_N (cellsW (childWord P))+Z.of_N g0+Z.of_nat (hdd true)=
   -T-2*Z.of_nat P-6).
 { change (cellsW (childWord P)) with (kapG 3 P). unfold g0. rewrite Z2N.id by lia.
   unfold reserve. change (hdd true) with O. lia. }
 destruct (finish_childE P h P P T true Y (childWord P) g0 2 v ltac:(pose proof (proj1 Dy);lia) Size
    ltac:(lia) ltac:(lia) Ok Len Id ltac:(unfold g0;lia) Sh Y0p Cmp B)
    as (ii & m & Cost & Path).
 pose proof (small_cost P P P T ii m ltac:(lia) Cost) as Small.
 pose proof (lin3v04_short.short_token_large P T R Neg) as Tk.
 assert (Up:4096*(scale P*scale P)<=p4 (upperP ka)).
 { pose proof (compare_p4 (S (S (sizeM ka))) (upperP ka)
     ltac:(rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia)) as L2.
   rewrite !fourS in L2. rewrite (p4_eq (sizeM ka)) in L2. unfold sizeM,PEof in L2. fold P in L2.
   replace (Z.of_nat (2*P+4)) with (Z.of_nat P+Z.of_nat P+4) in L2 by lia.
   rewrite !Z.pow_add_r in L2 by lia. change (4^4) with 256 in L2. fold (scale P) in L2. lia. }
 assert (XX:scale P<=scale P*scale P) by nia.
 set (g:=N.of_nat w).
 assert (Hg:(4100<=g)%N) by (unfold g;nia).
 assert (Room:shortCost P P T<=Z.of_N g-4) by (unfold g;nia).
 destruct (short_walk P P T v ii m g (blocks ka i t) l R0 Cost Hg V6 Room) as [Tok5 Walk0].
 pose proof (short_token_small P T R Y0p) as TkU.
 assert (T4:T mod 4=0).
 { unfold T,lowStart,chargeAt.
   replace (24*scale P-(12*Z.of_nat P+16+4*x)) with ((6*scale P-3*Z.of_nat P-4-x)*4) by lia.
   apply Z.mod_mul. lia. }
 pose proof (lin3v04_res.short_token_res P T ltac:(lia) T4) as TkR.
 destruct (short_even_pos P T R Neg) as (SE0 & SE4).
 pose proof (short_cost_form P T Ch) as SCF.
 assert (Md:exists z,Z.of_nat P=4*z).
 { apply Nat.mod_divide in M4;[|lia]. destruct M4 as [z E]. exists (Z.of_nat z). unfold P. lia. }
 set (tk:=shortToken P P T) in *. set (sc:=shortCost P P T) in *.
 assert (Sc4:sc mod 4=0).
 { destruct Md as [z Md]. rewrite SCF.
   pose proof (Z.div_mod (shortE P P T) 4 ltac:(lia)) as D4. rewrite SE4 in D4.
   replace (shortE P P T+6*Z.of_nat P+12) with ((shortE P P T/4+6*z+3)*4) by lia.
   apply Z.mod_mul. lia. }
 assert (Sc0:0<=sc) by lia.
 exists (Z.to_N tk-2)%N,sc.
 exists (sRuns (WOv (P+P+3))++(S0,Z.to_N (Z.of_N g-4-sc))::R0).
 split.
 { pose proof (L_A P R) as EL. fold (scale P) in EL. rewrite lin3e0_fastphi.LpF_eq. lia. }
 split.
 { pose proof (Z.div_mod tk 4 ltac:(lia)) as D4. rewrite TkR in D4.
   replace (Z.of_N (Z.to_N tk-2)) with ((tk/4)*4) by lia. apply Z.mod_mul. lia. }
 split;[lia|]. split;[exact Sc4|]. split;[lia|]. split;[unfold g in *;nia|]. split;[exact Up|].
 split.
 { rewrite sRuns_den,den_cons1. replace (2*P+3)%nat with (P+P+3)%nat by lia.
   unfold g. rewrite nat_N_Z,Z_N_nat. reflexivity. }
 unfold before_merge. fold P x a b.
 specialize (Drop (ls l (btoks (blocks ka i t))) (Dd *> [S0]^^(N.to_nat g) *> den R0 0inf)).
 specialize (Path g (ls l (btoks (blocks ka i t))) (den R0 0inf) Hg).
 rewrite more_block,<-Ev.
 replace (Z.to_N tk-2+2)%N with (Z.to_N tk) by lia.
 refine (evstep_progress_trans _ _ _ _ _ (progress_trans _ _ _ _ _ Walk0)).
 - unfold pos in Drop. unfold Arr,trainS.
   unfold G,sixGap in Drop. rewrite lin3e0_fastphi.LpF_eq in Drop. exact Drop.
 - unfold freshAt. replace (Z.to_nat (reserve P T)) with (N.to_nat g0) by (unfold g0;lia).
   exact Path.
Qed.

(* lin3xh4_merge: the short merge on the pair-two contact for 352 < c <= 412, after ANY number t of markers (lin3e775 seek on lin3v08 base_shortX) *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3d28_dd lin3d40_bridge lin3e0_fastphi lin3e17_law lin3e17_ret lin3e20_asc lin3e20_zone lin3e212_merge lin3e213_pair lin3e213_train lin3e216_room lin3e221_blocks lin3e223_place lin3e223_token lin3e35_cst lin3e35_hcr lin3e35_kap lin3e35_wok lin3e37_lean lin3e38_sz lin3e39_sz lin3e448_cross lin3e525_tick lin3e701_range lin3e772_index lin3e774_clock lin3e774_residue lin3e774_switch lin3e775_base lin3e775_bill lin3e775_budget lin3e775_drop lin3e775_seed lin3e775_walk lin3e83_law lin3e92_inv lin3e93_sweep lin3e9_inv lin3e9_unit lin3f14_gap lin3m2_ahalf lin3r_round lin3r_rules lin3s7_blk lin3v04_base lin3v04_land lin3v04_res lin3v04_short.
From L3 Require lin3e16_turn lin3r13_psi lin3e775_clock lin3e775_child lin3e775_finish lin3e775_fit lin3e775_room lin3e775_short lin3e775_contact lin3e707_token lin3e103_asc lin3v08_short lin3v04_res lin3v04_short.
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
From L3 Require Import lin3e775_clock lin3e775_finish.
Local Notation marginSize := lin3e774_residue.marginSize.
(* the descent through the markers, for the entry residue of the pair-two contact (goodE in place of good) *)
Theorem seek_runE p h x :
 digits p h x -> (0<=x -> goodE p h x) ->
 forall n t q a b G,
 let T:=lowAim q a G in
 clock p x t n T -> q=(p+t)%nat -> (h<n)%nat ->
 (t<=n+3)%nat -> (t<>O -> -2*scale (S n)<=T) ->
 (a<=LpN (S q))%N -> (6<=G)%N -> (0<=T -> (2<=a)%N) ->
 let '(u,Y,v):=seek n T (label a b) in
 stopped p h x u Y v /\
 forall l rr, pos q a b G n l rr -[tm]->* freshAt (p+(p-u)) u Y v l rr.
Proof.
 intros D Good. pose proof (proj1 D) as Size.
 induction n as [|n IH];intros t q a b G T C Q H L M B F I;[lia|].
 pose proof (proj1 C) as Sum.
 cbn [seek]. destruct (Z.ltb_spec T 0) as [Neg|A].
 - replace (p+(p-S n))%nat with q by lia.
   exact (reach_negative p h x (S n) t q a b G D C Q H L M B F Neg).
 - assert (X:0<=x).
   { destruct C as [_ [_ R]]. destruct t.
     - change (T=x) in R. lia.
     - destruct R as (m & P & V).
       pose proof (scale_pos (S (S n))) as U. rewrite (scaleS (S (S n))) in V.
       destruct (Z_lt_ge_dec x 0);[|lia]. pose proof (scale_pos (S t)). nia. }
   pose proof (clock_left _ _ _ _ _ _ D C A) as [J Left].
   destruct (land_beforeE p h x t (S n) (S q) T (Good X) C ltac:(lia) A) as (w & Hit).
   destruct (lin3e775_mark.low_mark q n a b G w ltac:(lia) ltac:(lia) (conj (I A) B) F Hit)
      as (i & j & R & E & Pay & Run). fold T in E,Pay.
   assert (C1:clock p x (S t) n (lowAim (S q) i (lin3e775_mark.nextG n))).
   { rewrite E. exact (next_clock _ _ _ _ _ C). }
   assert (F1:(6<=lin3e775_mark.nextG n)%N) by (unfold lin3e775_mark.nextG;pose proof (LpN_ge5 n ltac:(lia));lia).
   pose proof (IH (S t) (S q) i j (lin3e775_mark.nextG n) C1 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(rewrite E;lia) (proj2 R) F1 (fun _=>proj1 R)) as Z.
   cbv zeta in Z. rewrite E,Pay in Z.
   destruct (seek n (4*T-2*scale (S n)) (label a b+3*T)) as [[u Y] v].
   destruct Z as [Cert Path]. split;[exact Cert|].
   intros l rr. exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ (Run l rr)) (Path l rr)).
Qed.
(* residue of the final aim and size of the token after the descent *)
Lemma seek_size n : forall T v, 15*T<8*scale n -> T mod 4=0 ->
 let '(u,Y,w):=seek n T v in ((1<=u)%nat -> Y mod 4=0) /\ v<=w<=v+3*scale n.
Proof.
 induction n as [|n IH];intros T v C M.
 - cbn [seek]. split;[lia|]. pose proof (scale_pos 0). lia.
 - cbn [seek]. destruct (Z.ltb_spec T 0) as [Neg|A].
   + split;[intros _;exact M|]. pose proof (scale_pos (S n)). lia.
   + pose proof (scale_pos n) as S0. rewrite (scaleS n) in C |- *.
     specialize (IH (4*T-2*(4*scale n)) (v+3*T) ltac:(lia)
       ltac:(replace (4*T-2*(4*scale n)) with ((T-2*scale n)*4) by ring;apply Z.mod_mul;lia)).
     destruct (seek n (4*T-2*(4*scale n)) (v+3*T)) as [[u Y] w]. destruct IH as (I1 & I2). split;[exact I1|]. lia.
Qed.
(* numbers of the shorter child after n of p levels are left, q+n=2p *)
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
Lemma cost_form ka q n T : ChSz (PK ka) -> (q+n=2*PK ka)%nat -> shortCost q n T=shortE q n T+6*Z.of_nat (PK ka)+12.
Proof.
 intros (_ & K1 & _) J. unfold shortCost. cbv zeta.
 replace (q+n+3)%nat with (S (2*PK ka+2)) by lia.
 rewrite lin3e35_cst.psiE_gen.
 pose proof (lin3e35_cst.cOv_gen (2*PK ka+2)) as C.
 replace (S (2*PK ka+2)) with (2*PK ka+3)%nat in C |- * by lia. rewrite K1 in C. lia.
Qed.
Lemma square_big X : 1000000<=X -> 1000000*X<=X*X. Proof. intro H. apply Z.mul_le_mono_nonneg_r;lia. Qed.
Lemma square_self a : 1<=a -> a<=a*a. Proof. intro H. rewrite <-(Z.mul_1_l a) at 1. apply Z.mul_le_mono_nonneg_r;lia. Qed.
Lemma prod_neg a T : 0<a -> T<=-1 -> a<= -(a*T). Proof. intros H N. pose proof (Z.mul_le_mono_nonneg_l T (-1) a ltac:(lia) N). lia. Qed.
Lemma child_numbers X a p0 Y XX aa aT Pz qz K L x T E qk v sc tk W :
 1000000<=X -> 3*L=4*X-1 -> 0<=Pz -> 12*Pz+4<=4*X -> K=24*L-9*Pz-4 -> 0<=x -> 15*(12*Pz+16+4*x)<=412*X ->
 1000000*X<=XX -> 4096*XX<=Y -> 0<a<=X -> 1<=p0<=a -> a<=aa -> a<= -aT -> T<= -1 -> -T<=8*X ->
 15*E= -(480*aT)+256*aa-76 -> 0<=qk<=8*X -> sc=E+6*Pz+12 -> sc<=256*XX+18*Pz+40 ->
 tk=E+qk-T-2*qz+10+2*(2*Pz+3) -> 0<=qz<=2*Pz -> K-3*x+6<=v<=K-3*x+6+3*X -> 2*Y<=W ->
 0<=sc /\ 4100<=W /\ sc<=W-4 /\ 6*L+2<=v /\ v<=64*X /\ p0+2<=tk<=64*Y+2 /\ Y<=W-4-sc.
Proof. intros. repeat split;lia. Qed.
(* the merge: v = the token the descent leaves on the pile, g = the gap behind the train *)
Definition shortMergeD ka i t :=
 forall l w R, 2*p4 (upperP ka)<=Z.of_nat w -> exists v g sc Rt,
  (L6K ka+2<=v)%N /\ Z.of_N v<=64*p4 (PK ka) /\
  p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka) /\ Z.of_N g mod 4=0 /\
  sc mod 4=0 /\ 0<=sc<=256*(scale (PK ka)*scale (PK ka))+18*Z.of_nat (PK ka)+40 /\
  p4 (upperP ka)<=Z.of_nat w-4-sc /\ 4096*(scale (PK ka)*scale (PK ka))<=p4 (upperP ka) /\
  den Rt 0inf=WOv (2*PK ka+3) *> [S0]^^(Z.to_nat (Z.of_nat w-4-sc)) *> den R 0inf /\
  before_merge ka i t w l (den R 0inf) -[tm]->+
   Walk (ls l (btoks (blocks ka i t))) [v] (g+2)%N Rt.
(* room for the whole child behind the last marker *)
Theorem child_roomE ka x n T v :
 let P:=PK ka in let h:=hK ka in let t:=(P-n)%nat in let q:=(P+t)%nat in
 (3<=ka)%nat -> x mod mZ h=clK ka -> 15*chargeAt P x<=412*scale P ->
 stopped P h (lowStart P x) n T v ->
 0<=T+scale (S q) /\ (completeE h n q (Z.to_N (T+scale (S q))) \/ lin3e775_short.complete h n q (Z.to_N (T+scale (S q)))).
Proof.
 intros P h t q K R Band Stop.
 destruct Stop as (L & Left & C & Neg & Bound & Rest). fold t q in C,Bound,Rest.
 destruct (base_seed ka x 28 K R) as [D Good]. fold P h in D,Good.
 pose proof (scale_pos P) as X.
 specialize (Good ltac:(lia)). destruct Good as (_ & X0 & Sl & _ & En).
 pose proof (proj1 D) as Big. unfold marginSize in Neg.
 assert (F:T+scale (S q)+4<scale (S q)) by lia.
 destruct C as (E & _ & A).
 destruct (Nat.eq_dec t O) as [Z|B].
 - rewrite Z in A. change (T=lowStart P x) in A.
   assert (U:q=P) by (unfold q;lia).
   assert (Y:n=P) by lia. rewrite U in F. rewrite U,Y.
   replace (T+scale (S P)) with (28*scale P-chargeAt P x) in F |- *
      by (rewrite scaleS;unfold lowStart in A;lia).
   split;[lia|]. left. exact (narrow_firstE P h _ P X0 Sl En ltac:(lia) ltac:(lia) ltac:(lia) F).
 - specialize (Bound B).
   assert (J:scale (S (S (S n)))<=scale (S q)) by (unfold scale;apply Z.pow_le_mono_r;unfold q;lia).
   rewrite (scaleS (S (S n))), (scaleS (S n)), (scaleS n) in J.
   pose proof (scale_pos n). rewrite scaleS in Bound.
   assert (Enough:8*scale n<=15*(T+scale (S q))) by lia. split;[lia|]. right.
   rewrite (proj2 (Nat.eqb_neq _ _) B) in A. destruct A as (m & M & V).
   refine (narrow_laterE P h _ t n q _ m X0 Sl E ltac:(lia) ltac:(lia)
     ltac:(unfold q;lia) Enough ltac:(lia) M _).
   assert (W:scale (S q)=scale t*scale (S P)) by (rewrite <-scale_add;f_equal;unfold q;lia).
   rewrite W,(scaleS P). unfold lowStart in V. nia.
Qed.
Theorem base_shortD ka i t :
 (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 352*4^Z.of_nat (PK ka)<15*deficit ka i (2+t)<=412*4^Z.of_nat (PK ka) ->
 shortMergeD ka i t.
Proof.
 intros K V Data [Lo Hi] l w R0 W.
 pose proof (base_contact ka i t K Data) as C. cbv zeta in C.
 pose proof (remT_resH ka K i (2+t) ltac:(lia) V) as Mod.
 destruct Data as (Y0 & S1 & U & D).
 pose proof (regP ka K) as R.
 pose proof (lin3e39_sz.chP ka K) as Ch.
 set (P:=PK ka) in *. set (x:=remT ka i (2+t)) in *. set (h:=hK ka) in *.
 set (a:=exS P (Z.to_N x)) in *. set (b:=exN P (Z.to_N x)) in *.
 set (G:=(sixGap P-4)%N) in *.
 change (352*scale P<15*chargeAt P x) in Lo. change (15*chargeAt P x<=412*scale P) in Hi.
 pose proof (scale_pos P) as Xp. pose proof (proj1 R) as Big.
 pose proof (n_A P R) as NA. pose proof (A_big P R) as AB. pose proof (L_A P R) as LA. fold (scale P) in NA,AB,LA.
 assert (J:Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N 4) by (change (Z.of_N 4) with 4;lia).
 assert (HG:(6<=G)%N) by exact (proj1 (proj2 C)).
 assert (E1:lowAim P a G=lowStart P x).
 { unfold lowAim,lowStart,scale,chargeAt. rewrite (low_correction P ltac:(lia)),(proj1 (proj2 R)).
   pose proof (KR_R _ R) as EK. pose proof (pow4_L P) as L. rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by lia.
   pose proof (LpN_lin P) as LB. unfold G,sixGap in *. rewrite lin3e0_fastphi.LpF_eq in *. lia. }
 assert (E2:label a b=KR P-3*x+6) by (unfold label;lia).
 assert (E3:(a<=LpN (S P))%N).
 { destruct (N.le_gt_cases a (LpN (S P))) as [A|A];[exact A|].
   pose proof (proj2 (bank_comparison P a x 4 R S1 J) ltac:(lia)) as F.
   unfold edgeAt in F. change (Z.of_N 4) with 4 in F. fold (scale P) in F. lia. }
 assert (E4:0<=lowStart P x -> (2<=a)%N).
 { intro Pos. unfold lowStart,scale,chargeAt in Pos.
   pose proof (lin3e16_turn.bOf_psi _ _ S1) as E. rewrite D in E.
   rewrite (psiO_R P R),uE_zero,(cQ_R P R),(KR_R P R) in E.
   unfold lin3r13_psi.psi at 1 in E. unfold scale in *. lia. }
 destruct (base_seed ka x 24 K Mod) as [Dg Gd]. fold P h in Dg,Gd.
 change (24*scale P-chargeAt P x) with (lowStart P x) in Dg,Gd.
 assert (Ck:clock P (lowStart P x) 0 P (lowAim P a G)).
 { rewrite E1. apply first_clock. unfold lowStart. lia. }
 pose proof (proj1 Dg) as Sz.
 pose proof (seek_runE P h _ Dg Gd P O P a b G Ck ltac:(lia) ltac:(lia) ltac:(lia)
   ltac:(lia) E3 HG ltac:(rewrite E1;exact E4)) as F.
 cbv zeta in F. rewrite E1,E2 in F.
 assert (T4:lowStart P x mod 4=0).
 { unfold lowStart,chargeAt.
   replace (24*scale P-(12*Z.of_nat P+16+4*x)) with ((6*scale P-3*Z.of_nat P-4-x)*4) by lia.
   apply Z.mod_mul. lia. }
 pose proof (seek_size P (lowStart P x) (KR P-3*x+6) ltac:(unfold lowStart;lia) T4) as SS.
 destruct (seek P (lowStart P x) (KR P-3*x+6)) as [[n T] v]. destruct F as [Stop Run]. destruct SS as (TM & Vb).
 destruct (child_roomE ka x n T v K Mod Hi Stop) as [Pos Cl]. fold P h in Pos,Cl.
 pose proof Stop as (Ln & Lt & Clk & Neg & Bd & V6 & Res & A). unfold marginSize in Neg.
 set (q:=(P+(P-n))%nat) in *.
 assert (QN:(q+n=2*P)%nat) by (unfold q;(clear - Big G HG Ln P h x; lia)).
 destruct (base_seed ka x 28 K Mod) as [_ G28]. fold P h in G28. destruct (G28 ltac:((clear - AB G HG Hi LA Lo P h x; lia))) as (_ & _ & (Hh & _ & Size & _) & _).
 specialize (TM ltac:((clear - Big G HG Lt P QN h q x; lia))).
 destruct (child_top q ltac:(unfold q;(clear - Big G HG P h x; lia))) as (Ok & Len & _ & Id & _).
 set (g0:=Z.to_N (reserve q T)) in *.
 assert (B:Z.of_nat 2+Z.of_N (cellsW (childWord q))+Z.of_N g0+Z.of_nat (hdd true)=
   -T-2*Z.of_nat q-6).
 { change (cellsW (childWord q)) with (kapG 3 q). unfold g0. rewrite Z2N.id by lia.
   unfold reserve. change (hdd true) with O. lia. }
 assert (Fin:exists ii m,bill q n T true (T+scale (S q)) ii m /\ forall g l rr,(4100<=g)%N ->
   live n true (childWord q) g0 2 v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v ii m g l rr).
 { destruct Cl as [Cl|Cl].
   - exact (finish_childE P h q n T true _ (childWord q) g0 2 v ltac:((clear - Hh Ln P h; lia)) Size ltac:(unfold q;(clear - Big G HG P Res h q x; lia)) ltac:((clear - P QN q; lia)) Ok Len Id
       ltac:(unfold g0;(clear - G HG P Res h q x; lia)) A Pos Cl B).
   - exact (finish_child P h q n T true _ (childWord q) g0 2 v ltac:((clear - Hh Ln P h; lia)) Size ltac:(unfold q;(clear - Big G HG P Res h q x; lia)) ltac:((clear - P QN q; lia)) Ok Len Id
       ltac:(unfold g0;(clear - G HG P Res h q x; lia)) A Pos Cl B). }
 destruct Fin as (ii & m & Cost & Path).
 pose proof (small_cost P q n T ii m QN Cost) as Small.
 pose proof (even_value P q n T QN ltac:(lia)) as EV. pose proof (even_mod q n T) as SE4.
 pose proof (cost_form ka q n T Ch QN) as SCF. fold P in SCF.
 pose proof (token_mod P q n T QN ltac:((clear - Big EV G HG Lt P QN Res SE4 TM h q x; lia)) TM) as TkR.
 assert (Up:4096*(scale P*scale P)<=p4 (upperP ka)).
 { pose proof (compare_p4 (S (S (sizeM ka))) (upperP ka)
     ltac:(rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;(clear - Big EV G HG P Res SE4 TM h q x; lia))) as L2.
   rewrite !fourS in L2. rewrite (p4_eq (sizeM ka)) in L2. unfold sizeM,PEof in L2. fold P in L2.
   replace (Z.of_nat (2*P+4)) with (Z.of_nat P+Z.of_nat P+4) in L2 by lia.
   rewrite !Z.pow_add_r in L2 by (first [clear - Big EV G HG P Res SE4 TM h q x; lia | clear; lia | clear - Big P; lia | lia]). change (4^4) with 256 in L2. fold (scale P) in L2. lia. }
 assert (XX:1000000*scale P<=scale P*scale P) by exact (square_big _ AB).
 pose proof (scale_pos n) as N0.
 assert (SN:scale n<=scale P) by (unfold scale;apply Z.pow_le_mono_r;lia).
 assert (P0e:P=(2*P0K ka+2)%nat) by reflexivity.
 assert (P0n:p4 (P0K ka)<=scale n) by (rewrite p4_eq;unfold scale;apply Z.pow_le_mono_r;(first [clear - Big EV G HG Len Lt P P0e QN Res SE4 TM h q x; lia | clear; lia | lia])).
 assert (P1:1<=p4 (P0K ka)) by (rewrite p4_eq;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K ka)) ltac:(lia) ltac:(lia));lia).
 pose proof (prod_neg (scale n) T N0 ltac:(clear - Neg;lia)) as AT.
 pose proof (square_self (scale n) ltac:(clear - N0;lia)) as AA.
 assert (T8:-T<=8*scale P).
 { destruct (Nat.eq_dec (P-n) 0) as [Z|Z].
   - assert (Eq:q=P) by (unfold q;(clear - EV G HG P Res SE4 TM Z h q x; lia)). rewrite Eq,scaleS in Pos. (clear - AB G HG Hi LA Lo P Pos Res TM Z h q x; lia).
   - specialize (Bd Z). rewrite scaleS in Bd. (clear - Bd EV G HG LA P Res SE4 SN TM Z h q x; lia). }
 pose proof (qK_closed (n-1)) as Eq. replace (S (S (n-1))) with (S n) in Eq by (clear - Ln;lia). fold (scale (S n)) in Eq. rewrite scaleS in Eq.
 pose proof (KR_R P R) as EK.
 set (sc:=shortCost q n T) in *. set (tk:=shortToken q n T) in *.
 assert (Etk:tk=shortE q n T+Z.of_N (qK (n-1))-T-2*Z.of_nat q+10+2*(2*Z.of_nat P+3)).
 { transitivity (shortE q n T+Z.of_N (qK (n-1))-T-2*Z.of_nat q+10+2*Z.of_nat (q+n+3));[reflexivity|]. clear - QN. lia. }
 assert (Qk:0<=Z.of_N (qK (n-1))<=8*scale P) by (clear - Eq SN N0;lia).
 assert (Hs:sc<=256*(scale P*scale P)+18*Z.of_nat P+40) by (rewrite Z.mul_assoc;exact Small).
 destruct (child_numbers (scale P) (scale n) (p4 (P0K ka)) (p4 (upperP ka)) (scale P*scale P) (scale n*scale n) (scale n*T) (Z.of_nat P) (Z.of_nat q)
   (KR P) (Z.of_N (LpN P)) x T (shortE q n T) (Z.of_N (qK (n-1))) v sc tk (Z.of_nat w) AB LA (Nat2Z.is_nonneg P) NA EK Y0 Hi XX Up (conj N0 SN) (conj P1 P0n) AA AT
   ltac:(clear - Neg;lia) T8 EV Qk SCF Hs Etk ltac:(clear - QN;lia) Vb W) as (Sc0 & W41 & ScW & Vlo & Vhi & Tkb & RestLo).
 pose proof (lin3f14_gap.scale_four ka K) as M4.
 assert (Md:exists z,Z.of_nat P=4*z).
 { apply Nat.mod_divide in M4;[|lia]. destruct M4 as [z E]. exists (Z.of_nat z). unfold P. (clear - E EV G HG P Res SE4 TM h q x; lia). }
 assert (Sc4:sc mod 4=0).
 { destruct Md as [z Md]. rewrite SCF. clear - Md SE4.
   pose proof (Z.div_mod (shortE q n T) 4 ltac:(lia)) as D4. rewrite SE4 in D4.
   replace (shortE q n T+6*Z.of_nat P+12) with ((shortE q n T/4+6*z+3)*4) by lia.
   apply Z.mod_mul. lia. }
 set (g:=N.of_nat w).
 assert (Hg:(4100<=g)%N) by (unfold g;clear - W41;lia).
 assert (Room:sc<=Z.of_N g-4) by (unfold g;rewrite nat_N_Z;exact ScW).
 destruct (short_walk q n T v ii m g (blocks ka i t) l R0 Cost Hg V6 Room) as [Tok5 Walk0].
 fold tk in Tok5,Walk0. fold sc in Walk0.
 exists (Z.to_N v),(Z.to_N tk-2)%N,sc.
 exists (sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_N g-4-sc))::R0).
 assert (Ev:Z.of_N (Z.to_N v)=v) by (apply Z2N.id;clear - V6;lia).
 assert (Et:Z.of_N (Z.to_N tk-2)=tk-2) by (clear - Tkb P1;lia).
 split;[rewrite lin3e0_fastphi.LpF_eq;clear - Vlo V6;lia|].
 split;[rewrite p4_eq,Ev;exact Vhi|].
 rewrite Et. split;[clear - Tkb;lia|]. split.
 { pose proof (Z.div_mod tk 4 ltac:(lia)) as D4. rewrite TkR in D4. clear - D4.
   replace (tk-2) with ((tk/4)*4) by lia. apply Z.mod_mul. lia. }
 split;[exact Sc4|]. split;[exact (conj Sc0 Hs)|]. split;[exact RestLo|]. split;[exact Up|].
 split.
 { rewrite sRuns_den,den_cons1. replace (2*P+3)%nat with (q+n+3)%nat by (clear - QN;lia).
   unfold g. rewrite nat_N_Z,Z_N_nat. reflexivity. }
 unfold before_merge. fold P x a b.
 specialize (Run (ls l (btoks (blocks ka i t))) (Dd *> [S0]^^(N.to_nat g) *> den R0 0inf)).
 specialize (Path g (ls l (btoks (blocks ka i t))) (den R0 0inf) Hg).
 rewrite lin3e103_asc.Walk_ls.
 replace (Z.to_N tk-2+2)%N with (Z.to_N tk) by (clear - Tkb P1;lia).
 refine (evstep_progress_trans _ _ _ _ _ (progress_trans _ _ _ _ _ Walk0)).
 - unfold pos in Run. unfold Arr,trainS.
   unfold G,sixGap in Run. rewrite lin3e0_fastphi.LpF_eq in Run. exact Run.
 - unfold freshAt. replace (Z.to_nat (reserve q T)) with (N.to_nat g0) by (unfold g0;lia).
   exact Path.
Qed.

(* 23 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c7_to_e531_head d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e15_to_e17_bval e221_to_e308_gate
 e225_to_e226_exit e22_aend_to_aend e28_to_e28_merge e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e772_bounds_to_bounds e774_to_e775_base
 e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e774_clock.
Import lin3e774_residue.
Local Open Scope Z_scope.
Definition clock p x (t n:nat) T :=
 (t+n=p)%nat /\ scale t<=8*scale n-15*T /\
 (if Nat.eqb t 0 then T=x else
  exists m,1<=m /\ T+scale (S (S n))*m=scale t*x+2*scale (S n)).
Definition digits p h x :=
 (3*h+4<=p)%nat /\
 exists d z, x=d+z*scale (S (S h)) /\ marginSize p<d /\
 d+marginSize p<scale (S (S h)) /\ marginSize p<scale h.
Lemma first_clock p x : 15*x<8*scale p -> clock p x 0 p x.
Proof. intro H. unfold clock. change (scale 0) with 1. repeat split;lia. Qed.
Lemma next_clock p x t n T : clock p x t (S n) T ->
 clock p x (S t) n (4*T-2*scale (S n)).
Proof.
 intros (P & D & E). unfold clock. rewrite (scaleS n) in D. rewrite (scaleS t),(scaleS (S n)),(scaleS n).
 split;[lia|]. split;[(clear - D;lia)|].
 destruct t as [|t].
 - change (scale 0) with 1. exists 1. change (T=x) in E. split;lia.
 - destruct E as (m & M & E). exists (16*m-7). split;[lia|].
   rewrite (scaleS (S (S n))), (scaleS (S n)), (scaleS n) in E. nia.
Qed.
Lemma clock_left p h x t n T : digits p h x -> clock p x t n T -> 0<=T ->
 (t<=n+1 /\ h+1<n)%nat.
Proof.
 intros [P _] [J [D _]] B.
 assert (K:(t<=n+1)%nat).
 { destruct (Nat.le_gt_cases t (n+1)) as [I|I];[assumption|].
   assert (H:scale (S (S n))<=scale t) by (unfold scale;apply Z.pow_le_mono_r;lia).
   rewrite !scaleS in H. pose proof (scale_pos n). lia. }
 lia.
Qed.
Lemma far_enough p h x t n T : digits p h x -> clock p x t n T ->
 (h<=n)%nat -> T<0 -> T< -marginSize p.
Proof.
 intros (P & d & z & E & D & B & R) (J & F & M) N Neg.
 assert (L:0<marginSize p) by (unfold marginSize;lia).
 assert (G:exists b,T=scale t*x+b*scale (S n)).
 { destruct t.
   - exists 0. change (scale 0) with 1. change (T=x) in M. lia.
   - destruct M as (m & _ & U). exists (2-4*m). rewrite (scaleS (S n)) in U. nia. }
 destruct G as [b G].
 destruct (Nat.lt_ge_cases t h) as [I|I].
 - destruct (scale_div (t+S (S h)) (S n) ltac:(lia)) as [v V].
   rewrite scale_add in V.
   assert (A:T=scale t*(d+(z+b*v)*scale (S (S h)))) by (rewrite G,E,V;ring).
   pose proof (scale_pos t) as Q. pose proof (scale_pos (S (S h))) as U.
   assert (Y:z+b*v<= -1).
   { destruct (Z_le_gt_dec (z+b*v) (-1));[lia|].
     assert (0<d+(z+b*v)*scale (S (S h))) by (clear - B D E L U g;nia). clear - A D E G H L Neg Q U V g;nia. }
   assert (d+(z+b*v)*scale (S (S h))< -marginSize p) by (clear - B D E L U Y;nia). clear - A B D E F G H L Neg Q V Y;nia.
 - destruct (scale_div h t I) as [a A]. destruct (scale_div h (S n) ltac:(lia)) as [v V].
   assert (O:T=(a*x+b*v)*scale h) by (rewrite G,A,V;ring).
   destruct (Z_le_gt_dec (a*x+b*v) (-1));nia.
Qed.
End lin3e774_clock.

Module lin3e774_ready.
Import lin3s7_blk lin3e19_can lin3e22_climb lin3e28_merge.
Local Open Scope N_scope.
Definition slope p h (T:N) :=
 (2<=h)%nat /\ (3*h<=p)%nat /\ 4*N.of_nat (2*p+1)+7<=p4 h /\
 T mod 4=0 /\ (T/p4 h) mod 4<>3 /\ okW (lowW (4*T) (h+1)).
Definition ready p h T :=
 (2<=h)%nat /\ (3*h<=p)%nat /\ 4*N.of_nat (2*p+1)+7<=p4 h /\
 T mod 4=0 /\ okW (lowW T (S p)) /\
 (T/p4 h) mod 4<>3 /\ okW (lowW (4*T) (h+1)).
Lemma first_ready p jw (T0 dm:N) :
 dm<p4 (S (S jw)) -> T0 mod p4 (S (S jw))=p4 (S (S jw))-dm ->
 mwin false p jw jw dm=true -> ready p jw T0.
Proof.
 intros Hdm Mod HW. destruct (window_start _ _ _ _ _ _ Hdm Mod HW) as (Hk0 & _ & Hp & Hsz & Hd4 & Hdx & Hwj & Ok).
 repeat (split;[assumption || (clear - Hp;lia)|]). exact Hwj.
Qed.
Lemma ready_slope p h x : ready p h x -> slope p h x.
Proof. unfold ready,slope. tauto. Qed.
Lemma slope_later p h t n M T x :
 slope p h x -> (1<=t)%nat -> (h<=n)%nat -> ClimbAt p (S p) x t n M T ->
 T mod 4=0 /\ okW (lowW T M).
Proof.
 intros (H & J & Size & Mod & Dig & W) T0 L C.
 split;[exact (climb_mod4 _ _ _ Mod _ _ _ _ C)|].
 destruct (Nat.lt_ge_cases t h) as [H0|H0].
 - exact (climb_W p (S p) h h 1 x ltac:(clear - H;lia) ltac:(clear;lia) ltac:(clear - J;lia) ltac:(clear - J;lia) ltac:(clear - Size;lia) Mod Dig W t n M T C T0 H0).
 - exact (climb_D p (S p) h h x ltac:(clear - H;lia) ltac:(clear;lia) ltac:(clear - J;lia) ltac:(clear - Size;lia) Mod t n M T C H0 L).
Qed.
End lin3e774_ready.

Module lin3e774_land.
Import lin3k_phi lin3s7_blk lin3e17_abs lin3e22_climb lin3e28_merge lin3e774_residue lin3e774_clock lin3e772_res lin3e774_ready.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition good p h x :=
 digits p h x /\ 0<=x /\
 ready p h (Z.to_N x) /\ ready p h (Z.to_N (x+scale (S (S p)))).
Lemma pre_stage p x t n M T m :
 (t+n=p)%nat -> M=(S p+t)%nat -> 0<=x -> 0<=T -> T<scale (S M) ->
 1<=m -> T+scale (S (S n))*m=scale t*x+2*scale (S n) ->
 ClimbAt p (S p) (Z.to_N x) t n M (Z.to_N T).
Proof.
 intros H J X U V L E. split;[exact H|]. split;[exact J|]. split.
 - apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact V.
 - exists (Z.to_N m),0%N. apply N2Z.inj. rewrite !N2Z.inj_add,!N2Z.inj_mul,!Z2N.id,!p4_NZ by lia. unfold scale in E. lia.
Qed.
(* the register of every size 3..W lands on a full word at the value T *)
Definition landable W (T:N) := forall M,(3<=M<=W)%nat -> (T<p4 (S M))%N -> exists Z0,landF M (Z.of_N T)=Some Z0.
(* what the descent needs of a seed, weaker than `good` *)
Definition goodL p h x := digits p h x /\ 0<=x /\ slope p h (Z.to_N x) /\ slope p h (Z.to_N (x+scale (S (S p)))) /\ landable (S p) (Z.to_N x).
Lemma good_L p h x : good p h x -> goodL p h x.
Proof.
 intros (D & X & A & B). refine (conj D (conj X (conj (ready_slope _ _ _ A) (conj (ready_slope _ _ _ B) _)))).
 destruct A as (_ & _ & _ & Mod & Ok & _). intros M L U. eexists. exact (landF_gen M _ Mod U (short_word (S p) M _ (proj2 L) Ok)).
Qed.
Theorem land_before p h x t n M T :
 goodL p h x -> clock p x t n T -> M=(S p+t)%nat -> 0<=T ->
 exists W, Land M T W.
Proof.
 intros [(Size & Dig) [X [A [B En]]]] C E D.
 pose proof (clock_left p h _ _ _ _ (conj Size Dig) C D) as J.
 destruct C as [P [Def R]].
 assert (U:T<scale (S M)).
 { assert (H:scale n<=scale (S M)) by (unfold scale;apply Z.pow_le_mono_r;lia).
   pose proof (scale_pos t). lia. }
 assert (H:(Z.to_N T<p4 (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact U).
 destruct t as [|t].
 - change (T=x) in R. subst T M. rewrite Nat.add_0_r in *. destruct (En (S p) ltac:(lia) H) as [Z0 F].
   rewrite Z2N.id in F by lia. exists Z0. exact (landF_ok (S p) x _ ltac:(lia) F).
 - destruct R as (m & L & Y).
   destruct (slope_later p h (S t) n M (Z.to_N T) _ A ltac:(lia) ltac:(lia) (pre_stage _ _ _ _ _ _ _ P E X D U L Y)) as [F1 F2].
   pose proof (landF_gen _ _ F1 H F2) as O. rewrite Z2N.id in O by lia. eexists. exact (landF_ok M T _ ltac:(lia) O).
Qed.
Theorem lower_tail p h x t n M T :
 digits p h x -> 0<=x -> slope p h (Z.to_N (x+scale (S (S p)))) -> clock p x t n T -> M=(S p+t)%nat -> (h<=n)%nat ->
 -2*scale (S n)<=T<0 ->
 let Y:=Z.to_N (T+scale (S M)) in
 0<=T+scale (S M) /\ CL n M Y /\
 exists u,NF u /\ ZF n M Y=(u++repCA (h-1))++[pB;pDp;pB].
Proof.
 intros (Size & _) X (H & J & Sz & Mod & Dig & W) [P [Def R]] E Left [Lo Neg] Y.
 destruct t as [|r];[change (T=x) in R;(clear - Dig Mod Neg R X Y;lia)|].
 set (t:=S r) in *. destruct R as (m & L & V).
 assert (B:scale (S M)=scale t*scale (S (S p))).
 { rewrite <-scale_add. f_equal. clear - Dig E Mod t;lia. }
 assert (Q:scale (S (S (S n)))<=scale (S M)).
 { unfold scale. apply Z.pow_le_mono_r;clear -E P t;unfold t in *;lia. }
 rewrite (scaleS (S (S n))), (scaleS (S n)) in Q.
 pose proof (scale_pos (S n)) as U.
 assert (Pos:0<=T+scale (S M)) by (clear - Dig Lo Mod Neg Q U;lia).
 split;[exact Pos|].
 assert (V2:T+scale (S M)+scale (S (S n))*m=scale t*(x+scale (S (S p)))+2*scale (S n)) by (rewrite B;clear - V;nia).
 pose proof (pre_stage p (x+scale (S (S p))) t n M (T+scale (S M)) m P E ltac:(pose proof (scale_pos (S (S p)));(clear - H0 X;lia))
    Pos ltac:(clear - Neg;lia) L V2) as A.
 assert (Low:(8*4^N.of_nat n<=15*Y)%N).
 { apply N2Z.inj_le. unfold Y. rewrite !N2Z.inj_mul,Z2N.id,p4_NZ by (clear - Pos;lia).
   change (Z.of_N 8) with 8. change (Z.of_N 15) with 15. fold (scale n).
   rewrite (scaleS n) in Lo,U,Q. clear - Lo Q U;lia. }
 exact (climb_from p (S p) h h 1 _ ltac:(clear - H;lia) ltac:(clear;lia) ltac:(clear - J;lia) ltac:(clear - J;lia) ltac:(clear - Sz;lia) Mod Dig W t n M Y A Low ltac:(unfold t;(clear;lia)) Left).
Qed.
End lin3e774_land.

Module lin3e774_tail.
Import lin3r_rules lin3t_round lin3k_phi lin3d25_train lin3s7_blk lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e22_climb lin3e28_merge
 lin3e774_residue lin3e774_clock lin3e774_switch lin3e774_land.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition through h M n w G :=
 exists u W, NF u /\ W=(u++repCA (h-1))++[pB;pDp;pB] /\
 okG W /\ length W=(M+n)%nat /\ (1<=idx W)%N /\
 Ev W=absT (Ev w+scale (S M)) G (dtsN n) /\
 forall l c rr, exists b,
 (N.of_nat b+cellsW W+1=N.of_nat c+cellsW w+absQ G (dtsN n))%N /\
 cfgR l c (reg true w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN n)) rr) -[tm]->*
 cfgR l b (reg false W) (tc t1 *> [S0]^^2 *> rr).
(* the full word is lowered at once, and then runs through the train, when the run of the lowered word is known *)
Lemma through_run h M n w G :
 (1<=n)%nat -> (2<=M)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 aim w G<= -(5*Z.of_nat M+8) -> 0<=aim w G+scale (S M) -> let Y:=Z.to_N (aim w G+scale (S M)) in
 (forall W g,(6<=g)%N -> aim W g=Z.of_N Y -> absF M (Ev W) W g (dtsN n)=Some (ZF n M Y,2%N)) ->
 (exists u,NF u /\ ZF n M Y=(u++repCA (h-1))++[pB;pDp;pB]) -> through h M n w G.
Proof.
 intros N0 Big K Len I H Room Pos Y Cl (u & Nu & Form).
 destruct (switch_run M w G ltac:(lia) K Len I H Room) as (D & U & B & Jump).
 destruct (top_ok M ltac:(lia)) as (Ok & LW & _ & IW).
 set (g:=(G-debit M w)%N) in *. set (W:=topWord M) in *.
 assert (H6:(6<=g)%N) by (unfold g;lia).
 assert (A:aim W g=Z.of_N Y) by (unfold Y;rewrite Z2N.id by exact Pos;exact U).
 pose proof (Cl W g H6 A) as Run. set (Zf:=ZF n M Y) in *.
 assert (EvEq:absT (Ev W) g (dtsN n)=absT (Ev w+scale (S M)) G (dtsN n)).
 { destruct n as [|j];[lia|]. cbn [dtsN absT]. unfold aim in U. f_equal. lia. }
 pose proof (e17_absorb M W g _ _ _ false 0inf 0 0inf Big Ok LW IW Run)
   as (Kf & Lf & If0 & Vf & _).
 rewrite dtsN_length in Lf.
 exists u,Zf. split;[exact Nu|]. split;[exact Form|]. split;[exact Kf|].
 split;[exact Lf|]. split;[exact If0|]. split;[exact (eq_trans Vf EvEq)|].
 intros l c rr.
 destruct (e17_absorb M W g _ _ _ false l (3*N.to_nat (lowering M w)+c)%nat rr Big Ok LW IW Run)
    as (_ & _ & _ & _ & b & Cost & Path).
 exists b. split.
 - destruct n;[lia|]. cbn [dtsN absQ] in Cost |- *. unfold g in Cost. lia.
 - exact (evstep_trans _ _ _ _ (Jump l c _) Path).
Qed.
Theorem switch_tail p h x t n M w G :
 goodL p h x -> clock p x t n (aim w G) -> M=(S p+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 -2*scale (S n)<=aim w G<0 -> through h M n w G.
Proof.
 intros (Dg & X & S1 & S2 & _) C E L K Len I H Neg.
 pose proof (far_enough _ _ _ _ _ _ Dg C L (proj2 Neg)) as Gap. pose proof (proj1 C) as Tot. pose proof (proj1 S1) as H2.
 destruct (lower_tail p h x t n M _ Dg X S2 C E L Neg) as (Pos & CL0 & Form).
 refine (through_run h M n w G ltac:(lia) ltac:(lia) K Len I H ltac:(unfold marginSize in Gap;lia) Pos _ Form).
 intros W g H6 A. exact (absF_CL n M _ W g (Ev W) ltac:(lia) H6 A CL0).
Qed.
End lin3e774_tail.

Module lin3e774_path.
Import lin3b1_jump lin3d25_train lin3s7_blk lin3e15_psi lin3e17_abs lin3e17_val lin3e774_residue lin3e774_clock lin3e774_switch lin3e774_land
 lin3e774_tail lin3e35_hcr.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma absorb_one h M n w G Z :
 (2<=M)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 Land M (aim w G) Z ->
 through h (S M) n Z (6*LpN n-4)%N ->
 through h M (S n) w G.
Proof.
 intros Big K L I H Landed (u & W & Nu & Form & F & Len & Idx & Val & Walk).
 destruct (Land_props _ _ _ Big Landed) as (_ & _ & _ & V).
 exists u,W. split;[exact Nu|]. split;[exact Form|]. split;[exact F|].
 split;[lia|]. split;[exact Idx|].
 cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq. split.
 - cbn [absT]. rewrite Val. f_equal. unfold aim in V. rewrite (scaleS (S M)). lia.
 - intros l c rr. pose proof (LpN_pos n).
   destruct (mark M true w Z G (N.to_nat (6*LpN n)) l c (trainR (map N.to_nat (dtsN n)) rr)
       K L Big I H ltac:(lia) Landed) as (v & Price & Step).
   destruct (Walk l v rr) as (b & Cost & Run).
   exists b. split;[cbn [absQ];lia|].
   replace (N.to_nat (6*LpN n)-4)%nat with (N.to_nat (6*LpN n-4)) in Step by lia.
   cbn [map trainR]. exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Step) Run).
Qed.
Theorem run_clock p h x :
 goodL p h x ->
 forall n t M w G, clock p x t n (aim w G) -> M=(S p+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 -2*scale (S n)<=aim w G -> through h M n w G.
Proof.
 intros Good. pose proof (proj1 (proj1 Good)) as Size.
 induction n as [|n IH];intros t M w G C E L K Len I H B.
 - pose proof (proj1 (proj1 (proj2 (proj2 Good))));lia.
 - destruct (Z_lt_ge_dec (aim w G) 0) as [Neg|Pos].
   + exact (switch_tail _ _ _ _ _ _ _ _ Good C E L K Len I H (conj B Neg)).
   + assert (A:0<=aim w G) by lia.
     destruct (land_before _ _ _ _ _ _ _ Good C E A) as [Z Hit].
     assert (Big:(2<=M)%nat) by lia.
     destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & V).
     pose proof (clock_left _ _ _ _ _ _ (proj1 Good) C A) as Left.
     assert (G6:(10<=6*LpN n)%N).
     { destruct n;[lia|]. rewrite LpN_S. pose proof (LpN_pos n). lia. }
     assert (Y:aim Z (6*LpN n-4)=4*aim w G-2*scale (S n)).
     { unfold aim in *. unfold scale. pose proof (pow4_L n). lia. }
     apply (absorb_one h M n w G Z Big K Len I H Hit).
     refine (IH (S t) (S M) Z (6*LpN n-4)%N _ ltac:(lia) ltac:(lia) Ok Lz Iz ltac:(lia) ltac:(lia)). rewrite Y. exact (next_clock _ _ _ _ _ C).
Qed.
End lin3e774_path.

Module lin3e775_bill.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_ddj lin3e17_law lin3e17_bval
 lin3e27_merge lin3e774_residue.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition afterValue n Y := scale n*(Y+6*Z.of_N (LpN n)-6)-cK n.
Definition evenValue q n hb Y :=
 2048*scale (q+n-2)*(Z.of_nat (hdd hb)+1)+12-32*afterValue n Y.
Definition bill q n T hb Y i m :=
 let L:=(q+n+3)%nat in let E:=evenValue q n hb Y in
 (i<LpN L)%N /\
 3*Z.of_N i+Z.of_N m+3=E+Z.of_N (qK (n-1))-T-2*Z.of_nat q+8+2*Z.of_nat L /\
 psi (FE L tE) i=E-4*Z.of_nat L-8.
Lemma bill_exact q n T hb Y u b :
 NF u -> (length u+3=q+n)%nat -> okG (wEof hb u) ->
 Ev (u++[pB;pDp;pB])=afterValue n Y ->
 Z.of_N b+Z.of_N (cellsW (u++[pB;pDp;pB]))+Z.of_nat (hdd hb)=
 Z.of_N (qK (n-1))-T-2*Z.of_nat q-2 ->
 bill q n T hb Y (idx (wEof hb u)) (b+9).
Proof.
 intros N0 L K V C.
 pose proof (Ev_wE hb u N0) as A. rewrite V in A.
 replace (S (length u)) with (q+n-2)%nat in A by lia.
 assert (J:length (wEof hb u)=(q+n+3)%nat) by (rewrite wE_length;lia).
 pose proof (cells_wE hb u N0) as D.
 pose proof (idx3 _ (okG_fex _ K)) as B. rewrite J in B.
 pose proof (psiE_Ev _ _ K J) as F.
 pose proof (proj1 (proj2 (okG_blk _ K))) as I. rewrite J in I.
 unfold bill,evenValue,scale. split;[exact I|]. split;lia.
Qed.
End lin3e775_bill.

Module lin3e775_end.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d28_dd lin3s7_blk lin3e15_psi lin3e17_word lin3e17_ddj lin3e22_climb lin3e22_aend.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma variable_end p h hb u0 (n1:nat) g l rr L :
 (2<=h)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N -> NF u0 ->
 length ((u0++repCA (h-1))++[pB;pDp;pB])=L -> (L<=2*p+1)%nat ->
 (62<=N.of_nat n1)%N -> (4100<=g)%N ->
 let u:=u0++repCA (h-1) in
 NF u /\ (length u+3=L)%nat /\ okG (wEof hb u) /\
 cfgR l n1 (reg hb (u++[pB;pDp;pB])) (tc t1 *> [S0]^^2 *> Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+
 cfgR l (N.to_nat (N.of_nat n1+9)) (enc (fst (phiFN (FE (L+3) tE) (idx (wEof hb u)))))
       (tc tE *> [S0]^^(N.to_nat (g-4)) *> rr).
Proof.
 intros H S0 N0 Len Cap Big G u.
 assert (Lu:(length u+3=L)%nat) by (unfold u;rewrite length_app in Len;cbn [length] in Len;lia).
 assert (Hu:NF u) by (apply NF_app;split;[exact N0|apply NF_repCA]).
 assert (E:okG (wEof hb u)).
 { unfold u. replace (h-1)%nat with (S (h-2)) by lia. apply okG_wE;[exact N0|].
   unfold u in Lu. rewrite length_app,repCA_length in Lu.
   pose proof (LpN_ge (2*(h-2)+6)).
   pose proof (p4_le h (2*(h-2)+6)%nat ltac:(lia)). lia. }
 split;[exact Hu|]. split;[exact Lu|]. split;[exact E|].
 pose proof (e17_ddj_iter hb u g l (N.of_nat n1) rr Hu E Big G) as Path.
 rewrite Nat2N.id in Path. replace (length u+6)%nat with (L+3)%nat in Path by lia. exact Path.
Qed.
End lin3e775_end.

Module lin3e775_short.
Import lin3k_phi lin3r20_jumpc lin3s7_blk lin3e19_can lin3e22_climb lin3e28_merge lin3e774_ready.
Local Open Scope Z_scope. Local Open Scope N_scope.
Definition complete h n M Y :=
 CL n M Y /\ exists u,NF u /\ ZF n M Y=(u++repCA (h-1))++[pB;pDp;pB].
Lemma narrow_last p h t W M Y x :
 slope p h x -> ClimbAt p (S p) x t h W Y ->
 (h<t)%nat -> (h<M<=W)%nat -> Y<p4 (S M) -> complete h h M Y.
Proof.
 intros D A J L U. pose proof D as (H & S0 & B & X & Dig & _).
 destruct (climb_word p (S p) h h x ltac:(clear - H;lia) ltac:(clear;lia) ltac:(clear - S0;lia) ltac:(clear - S0;lia) X _ _ _ _ A J)
    as (u & Nu & E & V).
 destruct (slope_later p h t h W Y x D ltac:(clear - H J;lia) ltac:(clear;lia) A) as [Mod Ok].
 assert (K:okW (lowW Y M)) by exact (short_word W M Y (proj2 L) Ok).
 destruct (lowW_hi (M-S h) (S h) Y) as [w F]. replace (M-S h+S h)%nat with M in F by (clear - Dig L;lia).
 assert (R:lowW Y (S h)=[pB]++repeat pD h).
 { rewrite <-V. apply lowW_eq.
   - constructor;[reflexivity|]. apply Forall_forall. intros a H0. apply repeat_spec in H0. subst a. reflexivity.
   - cbn [length app]. rewrite repeat_length. reflexivity. }
 rewrite R in F. pose proof (NF_lowW Y M) as N0. rewrite F in N0.
 apply NF_app in N0. rewrite F in K.
 assert (Val:Tv (w++[pB]++repeat pD h)=Y).
 { rewrite <-F. pose proof (Tv_lowW Y M) as A0. rewrite Mod,N.mod_small in A0 by exact U. clear - A0 Dig;lia. }
 destruct h as [|r];[(clear - H;lia)|].
 destruct (cl_C r M w (proj1 N0) K ltac:(rewrite <-F;apply lowW_length)) as [C Z].
 rewrite Val in C,Z. split;[exact C|]. exists w. rewrite Nat.sub_1_r. exact (conj (proj1 N0) Z).
Qed.
Theorem narrow_rest p h x : slope p h x ->
 forall d t n W M Y, (n=h+d)%nat -> (1<=t)%nat -> ClimbAt p (S p) x t n W Y -> 8*p4 n<=15*Y ->
 (h<M<=W)%nat -> Y<p4 (S M) -> complete h n M Y.
Proof.
 intro D. pose proof D as (H & S0 & Size & Mod0 & Dig & _).
 induction d as [|d IH];intros t n W M Y E T A Low L U.
 - replace n with h in * by lia. pose proof (proj1 A).
   exact (narrow_last _ _ _ _ _ _ _ D A ltac:(lia) L U).
 - destruct n as [|n];[(clear - Dig E H;lia)|].
   destruct (climb_next _ _ _ _ _ _ _ A Low) as (K & B & Low1).
   assert (U1:4*Y-2*p4 (S n)<p4 (S (S M))) by (rewrite (pow4_S (S M));(clear - Dig U;lia)).
   destruct (IH (S t) n (S W) (S M) _ ltac:(clear - Dig E;lia) ltac:(clear - T;lia) B Low1 ltac:(clear - L;lia) U1) as [C Z].
   destruct (slope_later p h t (S n) W Y x D T ltac:(clear - E;lia) A) as [Mod Ok].
   destruct n as [|n];[(clear - Dig E H;lia)|]. split;[|exact Z].
   exact (conj Mod (conj U (conj (short_word W M Y (proj2 L) Ok) (conj K C)))).
Qed.
End lin3e775_short.

Module lin3e775_finish.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs
 lin3e17_val lin3e17_ddj lin3e17_law lin3e22_climb lin3e22_aend lin3e774_residue lin3e774_switch lin3e775_end lin3e775_bill.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition post q n v i m g l rr :=
 cfgR (ls l [2%nat;Z.to_nat v]) (N.to_nat m)
  (enc (fst (phiFN (FE (q+n+3) tE) i))) (tc tE *> [S0]^^(N.to_nat (g-4)) *> rr).
Definition live n hb w G c v l rr :=
 cfgR (ls l [2%nat;Z.to_nat v]) c (reg hb w)
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN n)) rr).
Theorem finish_child p h q n T hb Y w G c v :
 (2<=h<n)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 (2<=q)%nat -> (q+n<=2*p+1)%nat -> okG w -> length w=q -> (1<=idx w)%N ->
 (6<=G)%N -> aim w G=Y -> 0<=Y -> (forall T0,Y=Z.of_N T0 -> absF q (Ev w) w G (dtsN n)=Some (ZF n q T0,2%N)) ->
 (exists u,NF u /\ ZF n q (Z.to_N Y)=(u++repCA (h-1))++[pB;pDp;pB]) ->
 Z.of_nat c+Z.of_N (cellsW w)+Z.of_N G+Z.of_nat (hdd hb)= -T-2*Z.of_nat q-6 ->
 exists i m,bill q n T hb Y i m /\ forall g l rr,(4100<=g)%N ->
 live n hb w G c v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Proof.
 intros H Size Big Cap K L I D A Pos Run (u & Nu & Form) B.
 pose proof (Run (Z.to_N Y) ltac:(rewrite Z2N.id by lia;reflexivity)) as Full. rewrite Form in Full.
 set (W:=(u++repCA (h-1))++[pB;pDp;pB]) in *.
 destruct (e17_absorb q w G _ _ _ hb 0inf c 0inf Big K L I Full)
   as (Kw & Len & Iw & V & b & C & _).
 rewrite dtsN_length in Len.
 assert (Cost:Z.of_nat b+Z.of_N (cellsW W)+Z.of_nat (hdd hb)=
    Z.of_N (qK (n-1))-T-2*Z.of_nat q-2).
 { rewrite absQ_G in C by lia. lia. }
 assert (Enough:(62<=N.of_nat b)%N).
 { pose proof (cellsW_le3 W) as U. rewrite Len in U. rewrite absQ_G in C by lia.
   pose proof (qK_ge (n-1)) as F. pose proof (p4_le h (n-1)%nat ltac:(lia)) as R.
   clear -U F R C Size H Cap. lia. }
 destruct (variable_end p h hb u b 4100 0inf 0inf (q+n) (proj1 H) Size Nu Len Cap Enough ltac:(clear;lia))
   as (Nf & Lf & O & _).
 exists (idx (wEof hb (u++repCA (h-1)))),(N.of_nat b+9)%N. split.
 - refine (bill_exact q n T hb Y (u++repCA (h-1)) (N.of_nat b) Nf Lf O _ _).
   + rewrite absT_G in V by lia. unfold aim in A. unfold afterValue,scale. rewrite <-A. exact V.
   + rewrite nat_N_Z. exact Cost.
 - intros g l rr M.
   destruct (e17_absorb q w G _ _ _ hb (ls l [2%nat;Z.to_nat v]) c (Dd *> [S0]^^(N.to_nat g) *> rr)
      Big K L I Full) as (_ & _ & _ & _ & a & Price & Path).
   replace a with b in Path by lia.
   eapply evstep_progress_trans;[exact Path|].
   exact (proj2 (proj2 (proj2 (variable_end p h hb u b g (ls l [2%nat;Z.to_nat v]) rr (q+n) (proj1 H) Size Nu Len Cap Enough M)))).
Qed.
End lin3e775_finish.

Module lin3e775_fit.
Import lin3e774_residue lin3e772_res lin3e774_land lin3e774_ready lin3e28_merge lin3e775_short.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma narrow_later p h x t n M Y m :
 0<=x -> slope p h (Z.to_N x) -> (t+n=p)%nat -> (1<=t)%nat -> (h<=n)%nat -> (h<M<=S p+t)%nat ->
 8*scale n<=15*Y -> Y<scale (S M) ->
 1<=m -> Y+scale (S (S n))*m=scale t*x+2*scale (S n) ->
 complete h n M (Z.to_N Y).
Proof.
 intros X D E T L U B F I Eq. pose proof (scale_pos n) as Pos.
 assert (H:scale (S M)<=scale (S (S p+t))) by (unfold scale;apply Z.pow_le_mono_r;lia).
 refine (narrow_rest p h _ D (n-h) t n _ M _ ltac:(lia) T (pre_stage p x t n (S p+t) Y m E eq_refl X ltac:(lia) ltac:(lia) I Eq) _ U _).
 - apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by lia. exact B.
 - apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact F.
Qed.
Lemma narrow_first p h x M :
 good p h x -> (h<M<=S p)%nat ->
 8*scale p<=15*x -> x<scale (S M) -> complete h p M (Z.to_N x).
Proof.
 intros Good L Low Hi. pose proof Good as (D & X & R & _).
 pose proof R as (H & Size & _ & Mod & Ok & _).
 destruct p as [|p];[lia|].
 pose proof (scale_pos p).
 assert (B:8*scale p<=15*(4*x-2*scale (S p))) by (rewrite scaleS in Low |- *;lia).
 assert (F:4*x-2*scale (S p)<scale (S (S M))) by (rewrite (scaleS (S M)),(scaleS p);lia).
 assert (C:complete h p (S M) (Z.to_N (4*x-2*scale (S p)))).
 { refine (narrow_later (S p) h x 1 p (S M) _ 1 X (ready_slope _ _ _ R) ltac:(lia) ltac:(lia) ltac:(lia)
     ltac:(lia) B F ltac:(lia) _). rewrite (scaleS (S p)). change (scale 1) with 4. lia. }
 assert (Y:(2*(4^N.of_nat (S p))<=4*Z.to_N x)%N).
 { apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by lia. fold (scale (S p)).
   change (Z.of_N 2) with 2. change (Z.of_N 4) with 4. rewrite (scaleS p) in *;lia. }
 assert (U:(Z.to_N x<(4^N.of_nat (S M)))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact Hi).
 replace (Z.to_N (4*x-2*scale (S p))) with (4*Z.to_N x-2*(4^N.of_nat (S p)))%N in C.
 2:{ apply N2Z.inj. rewrite N2Z.inj_sub by exact Y. rewrite !N2Z.inj_mul,p4_NZ,!Z2N.id by (try rewrite (scaleS p) in *;lia). reflexivity. }
 destruct p;[lia|]. split;[|exact (proj2 C)].
 exact (conj Mod (conj U (conj (short_word _ M _ (proj2 L) Ok) (conj Y (proj1 C))))).
Qed.
End lin3e775_fit.

Module lin3v04_land.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e17_val lin3e19_can lin3e774_residue lin3e17_abs lin3e22_climb lin3e28_merge lin3e772_res
 lin3e774_clock lin3e774_land lin3e775_short lin3e775_fit lin3e774_ready.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 k := (4 ^ N.of_nat k)%N.
Local Notation p4_pos := lin3e19_can.p4_pos.
Definition goodE p h x :=
 digits p h x /\ 0<=x /\
 slope p h (Z.to_N x) /\ slope p h (Z.to_N (x+scale (S (S p)))) /\
 entryOK (S p) (Z.to_N x).
Lemma entry_window p k0 jw (T0 dm:N) :
 (dm<p4 (S (S jw)))%N -> (T0 mod p4 (S (S jw))=p4 (S (S jw))-dm)%N ->
 mwin true p k0 jw dm=true -> (3*jw<=p)%nat ->
 slope p jw T0 /\ entryOK (S p) T0.
Proof.
 intros Hdm Mod HW Big. destruct (window_start _ _ _ _ _ _ Hdm Mod HW) as (Hk0 & Hkj & _ & Hsz & Hd4 & Hdx & Hwj & Ok).
 split;[|exact Ok]. split;[clear - Hk0 Hkj;lia|]. split;[exact Big|]. split;[|exact (conj Hd4 (conj Hdx Hwj))].
 exact (N.le_trans _ _ _ Hsz (N.pow_le_mono_r 4 (N.of_nat k0) (N.of_nat jw) ltac:(discriminate) ltac:(clear - Hkj;lia))).
Qed.
Lemma from_windowE P k0 h A T :
 let M:=scale (S (S h)) in
 mwin true P k0 h (Z.to_N (A mod M))=true -> (3*h<=P)%nat ->
 0<=T -> (exists z,T= -A+z*M) ->
 slope P h (Z.to_N T) /\ entryOK (S P) (Z.to_N T).
Proof.
 intros M W Big H [z E]. pose proof (scale_pos (S (S h))) as L. fold M in L.
 pose proof (proj2 (window_sign _ _ _ _ _ W)) as B. fold (scale (S (S h))) in B;fold M in B.
 pose proof (Z.mod_pos_bound A M L) as D.
 refine (entry_window P k0 h _ _ _ _ W Big).
 - apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact (proj2 D).
 - apply N2Z.inj. rewrite N2Z.inj_mod by (pose proof (p4_pos (S (S h)));lia).
   rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite Z2N.id,p4_NZ by lia;fold (scale (S (S h)));fold M;lia).
   rewrite !p4_NZ,!Z2N.id by lia. fold (scale (S (S h)));fold M. rewrite E,Z.mod_add by lia.
   apply Z.mod_opp_l_nz;lia.
Qed.
Lemma goodE_L p h x : goodE p h x -> goodL p h x.
Proof.
 intros (D & X & A & B & En). refine (conj D (conj X (conj A (conj B _)))). pose proof (proj1 (proj2 (proj2 (proj2 A)))) as Mod. intros M L U.
 apply (entry_land M (S p) _ L Mod);[|exact En]. destruct En as [E _]. set (T:=Z.to_N x) in *.
 assert (V:exists v,p4 (S M)=(64*v)%N).
 { exists (p4 (S M-3)). change 64%N with (4^3)%N. rewrite <-N.pow_add_r. f_equal. lia. }
 destruct V as [v V]. rewrite V in *. pose proof (N.div_mod (T+4) 64 ltac:(discriminate)) as Q. rewrite E in Q. clear - Q U. lia.
Qed.
Definition CLe (n M:nat) (T:N) : Prop :=
 match n with
 | S (S n') => (exists Z,landF M (Z.of_N T)=Some Z) /\
     (2*p4 (S (S n'))<=4*T)%N /\ CL (S n') (S M) (4*T-2*p4 (S (S n')))
 | _ => False
 end.
Lemma absF_CLe n M T w G (Tz:Z) : (6<=G)%N ->
 Tz-Z.of_N (G-2)=Z.of_N T -> CLe n M T -> absF M Tz w G (dtsN n)=Some (ZF n M T,2%N).
Proof.
 intros HG ET HC. destruct n as [|[|n]];[contradiction|contradiction|].
 destruct HC as ([Z0 Hit] & Hge & HC).
 cbn [dtsN]. rewrite !lin3e0_fastphi.LpF_eq.
 pose proof (LpN_pos (S n)) as HLp.
 cbn [absF].
 assert (B:((6 <=? G)%N && (4 <=? 6 * LpN (S n))%N)%bool = true)
   by (apply andb_true_intro; split; apply N.leb_le; lia).
 rewrite B,ET,Hit.
 change (ZF (S (S n)) M T) with (ZF (S n) (S M) (4 * T - 2 * p4 (S (S n)))).
 pose proof (absF_CL (S n) (S M) (4*T-2*p4 (S (S n)))%N Z0 (6*LpN (S n)-4)%N (4*Z.of_N T-8)
   ltac:(lia) ltac:(pose proof (LpN_S n);pose proof (LpN_pos n);lia)) as F.
 cbn [dtsN] in F. rewrite !lin3e0_fastphi.LpF_eq in F. apply F;[|exact HC].
 pose proof (six_LpN (S n)) as E6. lia.
Qed.
Definition completeE h n M Y :=
 CLe n M Y /\ exists u,NF u /\ ZF n M Y=(u++repCA (h-1))++[pB;pDp;pB].
Lemma narrow_firstE p h x M :
 0<=x -> slope p h (Z.to_N x) -> entryOK (S p) (Z.to_N x) -> (h<M<=S p)%nat -> (3<=M)%nat ->
 8*scale p<=15*x -> x+4<scale (S M) -> completeE h p M (Z.to_N x).
Proof.
 intros X R En L M3 Low Hi.
 pose proof R as (H & Size & _ & Mod & _).
 destruct p as [|p];[lia|].
 pose proof (scale_pos p).
 assert (B:8*scale p<=15*(4*x-2*scale (S p))) by (rewrite scaleS in Low |- *;lia).
 assert (F:4*x-2*scale (S p)<scale (S (S M))) by (rewrite (scaleS (S M)),(scaleS p);lia).
 assert (C:complete h p (S M) (Z.to_N (4*x-2*scale (S p)))).
 { refine (narrow_later (S p) h x 1 p (S M) _ 1 X R ltac:(lia) ltac:(lia) ltac:(lia)
     ltac:(lia) B F ltac:(lia) _). rewrite (scaleS (S p)). change (scale 1) with 4. lia. }
 assert (Y:(2*(4^N.of_nat (S p))<=4*Z.to_N x)%N).
 { apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by lia. fold (scale (S p)).
   change (Z.of_N 2) with 2. change (Z.of_N 4) with 4. rewrite (scaleS p) in *;lia. }
 replace (Z.to_N (4*x-2*scale (S p))) with (4*Z.to_N x-2*(4^N.of_nat (S p)))%N in C.
 2:{ apply N2Z.inj. rewrite N2Z.inj_sub by exact Y. rewrite !N2Z.inj_mul,p4_NZ,!Z2N.id by (try rewrite (scaleS p) in *;lia). reflexivity. }
 destruct p;[lia|]. split;[|exact (proj2 C)].
 split;[|exact (conj Y (proj1 C))].
 apply (entry_land M (S (S (S p))) _ ltac:(lia) Mod);[|exact En].
 apply N2Z.inj_lt. rewrite N2Z.inj_add,Z2N.id,p4_NZ by lia. exact Hi.
Qed.
End lin3v04_land.

Module lin3e774_third.
Import lin3e19_can lin3e28_merge lin3e774_residue lin3e774_clock lin3e772_res lin3e774_ready lin3e774_land lin3e772_index lin3e9_inv.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma from_window P h A T :
 let M:=scale (S (S h)) in
 mwin false P h h (Z.to_N (A mod M))=true ->
 0<=T -> (exists z,T= -A+z*M) -> ready P h (Z.to_N T).
Proof.
 intros M W H [z E]. pose proof (scale_pos (S (S h))) as L. fold M in L.
 pose proof (proj2 (window_sign _ _ _ _ _ W)) as B. fold (scale (S (S h))) in B;fold M in B.
 pose proof (Z.mod_pos_bound A M L) as D.
 refine (first_ready P h _ _ _ _ W).
 - apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact (proj2 D).
 - apply N2Z.inj. rewrite N2Z.inj_mod by (pose proof (p4_pos (S (S h)));lia).
   rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite Z2N.id,p4_NZ by lia;fold (scale (S (S h)));fold M;lia).
   rewrite !p4_NZ,!Z2N.id by lia. fold (scale (S (S h)));fold M. rewrite E,Z.mod_add by lia.
   apply Z.mod_opp_l_nz;lia.
Qed.
Theorem good_at P h x c b : let T:=b*scale P-chargeAt P x in
 digits P h T -> x mod mZ h=c -> mwin false P h h (Z.to_N (chargeAt P c mod scale (S (S h))))=true -> 0<=T -> good P h T.
Proof.
 intros T D R W X. split;[exact D|]. split;[exact X|]. pose proof (proj1 D) as Size.
 set (M:=scale (S (S h))) in *. set (a:=chargeAt P c) in *.
 destruct (scale_div (S (S h)) P ltac:(clear - Size;lia)) as [v V]. fold M in V.
 assert (F:T= -a+(b*v-x/mZ h)*M).
 { pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);(clear - H;lia))) as U.
   rewrite R in U. unfold T,a,chargeAt. rewrite V. replace M with (4*mZ h) by (unfold M;rewrite scaleS;reflexivity). clear - U;nia. }
 split.
 - exact (from_window P h a _ W X (ex_intro _ _ F)).
 - apply (from_window P h a _ W);[pose proof (scale_pos (S (S P)));(clear - H X;lia)|].
   exists (b*v-x/mZ h+16*v). rewrite F,(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
Theorem good_from P h x c : (10<=P)%nat ->
 digits P h (startT P x) -> x mod mZ h=c -> middle P x ->
 mwin false P h h (Z.to_N (chargeAt P c mod scale (S (S h))))=true -> good P h (startT P x).
Proof.
 intros K D R [Lo Hi] W. apply (good_at P h x c 8 D R W). change (0<=startT P x).
 assert (A:clock P (startT P x) 0 P (startT P x)) by (apply first_clock;unfold startT;lia).
 destruct (Z_le_gt_dec 0 (startT P x));[lia|]. pose proof (far_enough _ _ _ _ _ _ D A ltac:(pose proof (proj1 D);lia) ltac:(lia)).
 unfold startT,marginSize in *. clear - H Hi K;lia.
Qed.
End lin3e774_third.

Module lin3e775_seed.
Import lin3e774_residue lin3e772_index.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition lowStart P x := 24*scale P-chargeAt P x.
End lin3e775_seed.

Module lin3e775_walk.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3s3_ret lin3r13_psi lin3r19_jump lin3e9_inv lin3e17_ret lin3e20_asc
 lin3e17_law lin3e775_bill lin3e775_finish lin3e774_residue.
Local Open Scope nat_scope. Local Open Scope Z_scope.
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
 unfold post. fold P.
 replace (ls (ls l (btoks Bs)) [2%nat;Z.to_nat v]) with (ls l (btoks (Z.to_N v::Bs))).
 2:{ change (btoks (Z.to_N v::Bs)) with ([2%nat;N.to_nat (Z.to_N v)]++btoks Bs).
     rewrite ls_app3. replace (N.to_nat (Z.to_N v)) with (Z.to_nat v) by lia. reflexivity. }
 refine (ovf_walk _ _ _ _ _ _ _ _ I _). lia.
Qed.
End lin3e775_walk.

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

Module lin3e775_clock.
Import lin3r_rules lin3b1_jump lin3e774_residue.
Local Open Scope N_scope. Local Open Scope Z_scope.
Fixpoint seek (n:nat) (T v:Z) : nat*Z*Z :=
 match n with
 | O => (O,T,v)
 | S u => if T <? 0 then (n,T,v)
          else seek u (4*T-2*scale n) (v+3*T)
 end.
End lin3e775_clock.

Module lin3v04_res.
Import lin3b1_jump lin3e17_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma qK_res p : exists c, Z.of_N (qK p)=4*c+2*Z.of_nat p.
Proof.
 induction p as [|p [c IH]];[exists 0;reflexivity|].
 pose proof (LpN_Z (S p)) as EL.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in EL by lia.
 cbn [qK]. rewrite N2Z.inj_add,N2Z.inj_mul,IH. change (Z.of_N 6) with 6.
 set (L:=Z.of_N (LpN (S p))) in *.
 exists (c+(L-1)/4*6+1).
 lia.
Qed.
End lin3v04_res.

Module lin3x05_good.
Import lin3e774_residue lin3e774_land lin3e38_lvl lin3e772_index lin3e9_inv lin3e774_third lin3e38_win lin3e38_k2 lin3e20_zone lin3e35_kap.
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
 destruct (scale_div (S (S h)) P ltac:(unfold h;clear - Size;lia)) as [v E]. fold M in E.
 assert (Em:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
 exists (-(12*Z.of_nat P+16+4*c2z k)),(8*v+c2z k/mZ h-x/mZ h).
 split.
 - unfold startT,chargeAt. rewrite Em in E |- *.
   replace ((8*v+c2z k/mZ h-x/mZ h)*(4*mZ h)) with
     (8*(v*(4*mZ h))+4*(mZ h*(c2z k/mZ h))-4*(mZ h*(x/mZ h))) by ring. clear - B C E P R h;lia.
 - assert (Mh:scale h=1024*4^Z.of_nat k) by (unfold h;rewrite scale_add,Z.mul_comm;reflexivity).
   unfold marginSize,M. rewrite !scaleS,Mh. clear - U W;lia.
Qed.
Theorem first_good k x :
 let P:=PL k 1 in let h:=(k+5)%nat in
 (3<=k)%nat -> x mod mZ h=c2K k -> middle P x -> good P h (startT P x).
Proof.
 intros P h K R M. pose proof (P2_ka k K) as J. change (Pnx (PK k)) with P in J. assert (Size:(3*h+4<=P)%nat) by (unfold h;lia).
 exact (good_from P h x _ ltac:(lia) (conj Size (first_digit k x K R)) R M (mwin2_K k K)).
Qed.
End lin3x05_good.

Module lin3e777_bill.
Import lin3r_rules lin3r_round lin3k_phi lin3d28_dd lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_ddj lin3e17_law lin3e22_climb lin3e22_aend
 lin3e774_residue lin3e774_switch lin3e774_tail lin3e775_end lin3e775_bill lin3e775_finish.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma shift_value q n Y : (2<=q)%nat ->
 evenValue q n false (Y+scale (S q))=evenValue q n true Y.
Proof.
 intro Q.
 assert (D:scale n*scale (S q)=64*scale (q+n-2)).
 { rewrite <-scale_add. replace (n+S q)%nat with (3+(q+n-2))%nat by lia.
   rewrite scale_add. reflexivity. }
 unfold evenValue,afterValue. change (Z.of_nat (hdd false)) with 1.
 change (Z.of_nat (hdd true)) with 0. nia.
Qed.
Theorem finish_switch p h q n T Y w G c v :
 (2<=h<n)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 (2<=q)%nat -> (q+n<=2*p+1)%nat ->
 (6<=G)%N -> aim w G=Y -> through h q n w G ->
 Z.of_nat c+Z.of_N (cellsW w)+Z.of_N G= -T-2*Z.of_nat q-6 ->
 exists i m,bill q n T true Y i m /\ forall g l rr,(4100<=g)%N ->
 live n true w G c v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Proof.
 intros H Size Big Cap D A (u & W & Nu & Form & Kw & Len & Iw & V & Walk) B.
 subst W. set (W:=(u++repCA (h-1))++[pB;pDp;pB]) in *.
 destruct (Walk 0inf c 0inf) as (b & C & _).
 assert (Cost:Z.of_nat b+Z.of_N (cellsW W)+Z.of_nat (hdd false)=
    Z.of_N (qK (n-1))-T-2*Z.of_nat q-2).
 { rewrite absQ_G in C by lia. change (Z.of_nat (hdd false)) with 1. lia. }
 assert (Enough:(62<=N.of_nat b)%N).
 { pose proof (cellsW_le3 W) as U. rewrite Len in U. rewrite absQ_G in C by lia.
   pose proof (qK_ge (n-1)) as F. pose proof (p4_le h (n-1)%nat ltac:(lia)) as R.
   clear -U F R C Size H Cap. lia. }
 destruct (variable_end p h false u b 4100 0inf 0inf (q+n) (proj1 H) Size Nu Len Cap Enough ltac:(clear;lia))
   as (Nf & Lf & O & _).
 exists (idx (wEof false (u++repCA (h-1)))),(N.of_nat b+9)%N. split.
 - assert (V0:bill q n T false (Y+scale (S q)) (idx (wEof false (u++repCA (h-1)))) (N.of_nat b+9)).
   { refine (bill_exact q n T false _ (u++repCA (h-1)) (N.of_nat b) Nf Lf O _ _).
     - rewrite absT_G in V by lia. unfold aim in A. unfold afterValue.
       replace (Y+scale (S q)) with (Ev w+scale (S q)-Z.of_N (G-2)) by lia.
       exact V.
     - rewrite nat_N_Z. exact Cost. }
   unfold bill in V0. cbv zeta in V0. rewrite shift_value in V0 by lia. exact V0.
 - intros g l rr M.
   destruct (Walk (ls l [2%nat;Z.to_nat v]) c (Dd *> [S0]^^(N.to_nat g) *> rr))
      as (a & Price & Path).
   replace a with b in Path by lia.
   eapply evstep_progress_trans;[exact Path|].
   exact (proj2 (proj2 (proj2 (variable_end p h false u b g (ls l [2%nat;Z.to_nat v]) rr (q+n) (proj1 H) Size Nu Len Cap Enough M)))).
Qed.
End lin3e777_bill.

Module lin3e777_clock.
Import lin3s7_blk lin3e17_abs lin3e28_merge lin3e774_residue lin3e774_clock lin3e772_res lin3e774_ready lin3e774_land lin3e775_short lin3e775_fit.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition shiftable p h x r :=
 (2<=h /\ h<r<=S p)%nat /\ digits p h x /\
 (0<=x -> good p h x) /\ good p h (x+scale (S r)).
Lemma land_narrow p h x t n M T :
 digits p h x -> (0<=x -> good p h x) ->
 clock p x t n T -> (2<=M<=S p+t)%nat -> 0<=T<scale (S M) ->
 exists W, Land M T W.
Proof.
 intros Dig Good C Bound [D U].
 assert (X:0<=x).
 { destruct C as [_ [_ R]]. destruct t.
   - change (T=x) in R. lia.
   - destruct R as (m & P & V).
     pose proof (scale_pos (S n)). rewrite (scaleS (S n)) in V.
     destruct (Z_lt_ge_dec x 0);[|lia]. pose proof (scale_pos (S t)). nia. }
 destruct (Good X) as [_ [_ [A _]]].
 pose proof (clock_left p h _ _ _ _ Dig C D) as J.
 destruct C as [P [Def R]].
 set (W:=(S p+t)%nat) in *.
 assert (V:T<scale (S W)).
 { assert (scale (S M)<=scale (S W)) by (unfold scale;apply Z.pow_le_mono_r;lia). lia. }
 assert (F:((Z.to_N T) mod 4=0)%N /\ okW (lowW (Z.to_N T) W)).
 { unfold W. destruct t as [|t].
   - change (T=x) in R. rewrite R,Nat.add_0_r. exact (conj (proj1 (proj2 (proj2 (proj2 A))))
       (proj1 (proj2 (proj2 (proj2 (proj2 A)))))).
   - destruct R as (m & L & Y).
     exact (slope_later p h (S t) n _ (Z.to_N T) _ (ready_slope _ _ _ A) ltac:(lia) ltac:(lia)
       (pre_stage _ _ _ _ _ _ _ P eq_refl X D V L Y)). }
 assert (H:(Z.to_N T<4^N.of_nat (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact U).
 pose proof (landF_gen _ _ (proj1 F) H (short_word W M _ (proj2 Bound) (proj2 F))) as O.
 rewrite Z2N.id in O by lia. eexists. exact (landF_ok M T _ ltac:(lia) O).
Qed.
Lemma lower_narrow p h x r t n M T :
 shiftable p h x r -> clock p x t n T -> M=(r+t)%nat -> (h<=n)%nat ->
 8*scale n<=15*(T+scale (S M)) -> T<0 ->
 0<=T+scale (S M) /\ complete h n M (Z.to_N (T+scale (S M))).
Proof.
 intros [Size [_ [_ Good]]] [P [_ R]] E L B Neg.
 split;[pose proof (scale_pos n);lia|].
 destruct t as [|t].
 - change (T=x) in R. replace n with p in * by lia. replace M with r in * by lia.
   subst T. exact (narrow_first p h _ r Good ltac:(lia) B ltac:(lia)).
 - destruct R as (m & J & V).
   refine (narrow_later p h _ (S t) n M _ m (proj1 (proj2 Good)) (ready_slope _ _ _ (proj1 (proj2 (proj2 Good)))) P ltac:(lia) L ltac:(lia) B ltac:(lia) J _).
   assert (D:scale (S M)=scale (S t)*scale (S r)).
   { rewrite <-scale_add. f_equal. lia. }
   rewrite D. nia.
Qed.
End lin3e777_clock.

Module lin3xu2_seed.
(* Numbers only.
   `windowed P h x`: the price's residue premise, once for all seeds: the digit form of 24X - A and the window test of A mod 4^(h+2).
   Every seed 24X - A + z 4^(h+2) then has the digit form and is `good` when nonnegative (window_seed).
   `track p x t n T`: lin3e774_clock.clock plus the exact value of T after t train markers (15T - 8 4^n = 4^t (15x - 8 4^p)); it is
   stable under a shift of the seed (track_shift), which is why strip j of the cascade is strip j-1 at a lowered price.
   `raise r j`: what j extra drops add to the seed: 2 4^(r+1) + 2 4^r + ... (j terms) = (8/3)(4^(r+1) - 4^(r+1-j)). *)
Import lin3b1_jump lin3e28_merge lin3e774_residue lin3e774_clock lin3e774_land lin3e774_third lin3e772_index lin3e775_seed lin3e775_clock.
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
(* The state behind a dropped marker: `halted`, and the label of a full word that runs down to the lower head digit.  One round of the cascade is in lin3xu9_cast. *)
Import lin3r_rules lin3t_round lin3b1_jump lin3d25_train lin3s7_blk lin3e15_psi lin3e17_word lin3e17_val lin3e774_switch lin3e35_cst lin3e774_residue
 lin3e775_drop lin3e775_base lin3xu2_seed.
Local Open Scope Z_scope.
Definition halted p h x r n T v :=
 let t:=(p-n)%nat in let q:=(r+t)%nat in
 (h<n<=p)%nat /\ track p x t n T /\ T< -marginSize p /\ 6<=v /\ 6<=reserve q T /\
 aim (childWord q) (Z.to_N (reserve q T))=T+scale (S q).
Lemma reserve_big p q T : (q<=2*p)%nat -> T< -marginSize p -> 6<=reserve q T.
Proof. intros H N0. pose proof (kapG_le 3 q). unfold reserve. unfold marginSize in N0. lia. Qed.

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
End lin3xu2_seek.

Module lin3xu9_res.
(* The residue of the price as a parameter.  The cascade's proof uses the digits of a seed at two places only:
   (land) while the value is >= 0 the register lands on a full word; (low) when it goes below zero one more climb is a complete child.
   `Residue G` is those two statements.  Instances: `res_good` (lin3e774_land.good: root, rows) and `res_goodE` (lin3v04_land.goodE: a stop).
   `run_shortG`: the fresh child's run over any Residue. *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d28_dd lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_abs lin3e17_val lin3d27_death
 lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock lin3e774_land lin3e774_tail
 lin3e775_short lin3e775_bill lin3e775_finish lin3e777_clock lin3xu2_seed lin3e22_climb lin3e774_ready lin3e775_fit lin3e774_path lin3v04_land.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Definition closed h n M Y := complete h n M Y \/ completeE h n M Y.
Definition seedG (G:nat->nat->Z->Prop) p h s := digits p h s /\ (0<=s -> G p h s).
Definition shiftG (G:nat->nat->Z->Prop) p h x r := (2<=h /\ h<r<=p)%nat /\ seedG G p h x /\ G p h (x+scale (S r)).
Record Residue (G:nat->nat->Z->Prop) : Prop := {
 rs_land : forall p h x t n M T, seedG G p h x -> clock p x t n T -> (3<=M<=S p+t)%nat -> 0<=T<scale (S M) -> exists W, Land M T W;
 rs_low : forall p h x r t n M T, shiftG G p h x r -> clock p x t n T -> M=(r+t)%nat -> (h<=n)%nat ->
  8*scale n<=15*(T+scale (S M)) -> T<0 -> 0<=T+scale (S M) /\ closed h n M (Z.to_N (T+scale (S M))) }.
Theorem res_good : Residue good.
Proof.
 split.
 - intros p h x t n M T [D G] C B U. exact (land_narrow p h x t n M T D G C ltac:(lia) U).
 - intros p h x r t n M T (R & [D G] & G2) C E L B N.
   assert (S0:shiftable p h x r) by (split;[lia|exact (conj D (conj G G2))]).
   destruct (lower_narrow p h x r t n M T S0 C E L B N) as [P K].
   exact (conj P (or_introl K)).
Qed.
Lemma clock_pos p h x t n T : digits p h x -> clock p x t n T -> 0<=T -> 0<=x.
Proof.
 intros _ [_ [_ R]] D. destruct t.
 - change (T=x) in R. lia.
 - destruct R as (m & P & V). pose proof (scale_pos (S n)). rewrite (scaleS (S n)) in V.
   destruct (Z_lt_ge_dec x 0);[|lia]. pose proof (scale_pos (S t)). nia.
Qed.
Lemma scale_64 M : (3<=M)%nat -> exists v,scale M=64*v.
Proof. intro H. destruct (scale_div 3 M H) as [v V]. exists v. rewrite V. change (scale 3) with 64. ring. Qed.
Lemma entry_edge M T W : 0<=T -> entryOK W (Z.to_N T) -> (2<=M)%nat -> T<scale (S M) -> T+4<scale (S M).
Proof.
 intros A [E _] H B. destruct (scale_64 (S M) ltac:(lia)) as [v V].
 pose proof (N.div_mod (Z.to_N T+4) 64 ltac:(lia)) as D. rewrite E in D. lia.
Qed.
Lemma land_goodE p h x t n M T : seedG goodE p h x -> clock p x t n T -> (3<=M<=S p+t)%nat -> 0<=T<scale (S M) -> exists W, Land M T W.
Proof.
 intros [Dig0 G] C B [D U].
 pose proof (clock_pos _ _ _ _ _ _ Dig0 C D) as X. pose proof (proj2 (G X)) as (_ & A & _ & En).
 pose proof (clock_left p h _ _ _ _ Dig0 C D) as J.
 destruct C as [P [Def R]]. destruct t as [|t].
 - change (T=x) in R. subst T. pose proof (entry_edge M x _ X En ltac:(lia) U) as Ed.
   destruct (entry_land M (S p) (Z.to_N x) ltac:(lia) (proj1 (proj2 (proj2 (proj2 A)))) ltac:(
     apply N2Z.inj_lt;rewrite N2Z.inj_add,Z2N.id,p4_NZ by lia;exact Ed) En) as [Z0 F].
   rewrite Z2N.id in F by lia. exists Z0. exact (landF_ok M x _ ltac:(lia) F).
 - destruct R as (m & L & Y). set (M0:=(S p+S t)%nat) in *.
   assert (U0:T<scale (S M0)).
   { assert (scale (S M)<=scale (S M0)) by (unfold scale;apply Z.pow_le_mono_r;lia). lia. }
   assert (F:((Z.to_N T) mod 4=0)%N /\ okW (lowW (Z.to_N T) M0)).
   { exact (slope_later p h (S t) n M0 (Z.to_N T) _ A ltac:(lia) ltac:(lia) (pre_stage _ _ _ _ _ _ _ P eq_refl X D U0 L Y)). }
   assert (H:(Z.to_N T<4^N.of_nat (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact U).
   pose proof (landF_gen _ _ (proj1 F) H (short_word M0 M _ (proj2 B) (proj2 F))) as O. rewrite Z2N.id in O by lia.
   eexists. exact (landF_ok M T _ ltac:(lia) O).
Qed.
Theorem res_goodE : Residue goodE.
Proof.
 split;[exact land_goodE|].
 intros p h x r t n M T (R & [Dig G] & G2) C E L B Neg. pose proof (scale_pos n) as N0.
 split;[lia|]. destruct G2 as (_ & X2 & Sl & _ & En).
 pose proof (far_enough _ _ _ _ _ _ Dig C L Neg) as Gap. unfold marginSize in Gap.
 destruct C as (P & Def & A). destruct t as [|t].
 - right. change (T=x) in A. subst T. replace n with p in * by lia. replace M with r in * by lia.
   exact (narrow_firstE p h _ r X2 Sl En ltac:(lia) ltac:(lia) B ltac:(lia)).
 - left. destruct A as (m & J & V).
   refine (narrow_later p h _ (S t) n M _ m X2 Sl P ltac:(lia) L ltac:(lia) B ltac:(lia) J _).
   assert (W:scale (S M)=scale (S t)*scale (S r)) by (rewrite <-scale_add;f_equal;lia).
   rewrite W. clear - V. nia.
Qed.
Lemma closed_run h n M Y w G Tz : (1<=n)%nat -> (6<=G)%N -> Tz-Z.of_N (G-2)=Z.of_N Y -> closed h n M Y ->
 absF M Tz w G (dtsN n)=Some (ZF n M Y,2%N) /\ exists u,NF u /\ ZF n M Y=(u++repCA (h-1))++[pB;pDp;pB].
Proof.
 intros N0 H A [[C F]|[C F]];(split;[|exact F]);[exact (absF_CL n M Y w G Tz N0 H A C)|exact (absF_CLe n M Y w G Tz H A C)].
Qed.
Lemma through_closed h M n w G :
 (1<=n)%nat -> (2<=M)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 aim w G<= -(5*Z.of_nat M+8) -> 0<=aim w G+scale (S M) -> closed h n M (Z.to_N (aim w G+scale (S M))) -> through h M n w G.
Proof.
 intros N0 Big K Len I H Room Pos Cl. refine (through_run h M n w G N0 Big K Len I H Room Pos _ _).
 - intros W g H6 A. exact (proj1 (closed_run h n M _ W g (Ev W) N0 H6 A Cl)).
 - destruct Cl as [[_ F]|[_ F]];exact F.
Qed.
Theorem run_shortG G p h x r : Residue G -> shiftG G p h x r ->
 forall n t M w g, clock p x t n (aim w g) -> M=(r+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=g)%N ->
 8*scale n<=15*(aim w g+scale (S M)) -> aim w g<scale (S M) -> through h M n w g.
Proof.
 intros Rs Sh. pose proof Sh as (Size & Sd & _). pose proof (proj1 Sd) as Dig.
 induction n as [|n IH];intros t M w g C E L K Len I H B U;[lia|].
 pose proof (proj1 C) as Tot.
 destruct (Z_lt_ge_dec (aim w g) 0) as [Neg|Pos].
 - pose proof (far_enough _ _ _ _ _ _ Dig C L Neg) as Gap. unfold marginSize in Gap.
   destruct (rs_low G Rs p h x r t (S n) M _ Sh C E L B Neg) as [Pos Cl].
   exact (through_closed h M (S n) w g ltac:(lia) ltac:(lia) K Len I H ltac:(lia) Pos Cl).
 - assert (A:0<=aim w g) by lia.
   destruct (rs_land G Rs p h x t (S n) M _ Sd C ltac:(lia) (conj A U)) as [Z Hit].
   assert (Big:(2<=M)%nat) by lia.
   destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & V).
   pose proof (clock_left _ _ _ _ _ _ Dig C A) as Left.
   assert (G6:(10<=6*LpN n)%N).
   { destruct n;[lia|]. rewrite LpN_S. pose proof (LpN_pos n). lia. }
   assert (Y:aim Z (6*LpN n-4)=4*aim w g-2*scale (S n)).
   { unfold aim in *. unfold scale. pose proof (pow4_L n). lia. }
   apply (absorb_one h M n w g Z Big K Len I H Hit).
   refine (IH (S t) (S M) Z (6*LpN n-4)%N _ ltac:(lia) ltac:(lia) Ok Lz Iz ltac:(lia) _ _).
   + rewrite Y. exact (next_clock _ _ _ _ _ C).
   + rewrite Y,(scaleS (S M)). rewrite (scaleS n) in B |- *. lia.
   + rewrite Y,(scaleS (S M)). pose proof (scale_pos (S n)). lia.
Qed.
Theorem finish_closed p h q n T hb Y w G c v :
 (2<=h<n)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 (2<=q)%nat -> (q+n<=2*p+1)%nat -> okG w -> length w=q -> (1<=idx w)%N ->
 (6<=G)%N -> aim w G=Y -> 0<=Y -> closed h n q (Z.to_N Y) ->
 Z.of_nat c+Z.of_N (cellsW w)+Z.of_N G+Z.of_nat (hdd hb)= -T-2*Z.of_nat q-6 ->
 exists i m,bill q n T hb Y i m /\ forall g l rr,(4100<=g)%N ->
 live n hb w G c v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Proof.
 intros H Size Big Cap K L I D A Pos Cl B. refine (finish_child p h q n T hb Y w G c v H Size Big Cap K L I D A Pos _ _ B).
 - intros T0 E. assert (T0=Z.to_N Y) by (rewrite E;symmetry;apply N2Z.id). subst T0. exact (proj1 (closed_run h n q _ w G (Ev w) ltac:(lia) D (eq_trans A E) Cl)).
 - destruct Cl as [[_ F]|[_ F]];exact F.
Qed.
End lin3xu9_res.

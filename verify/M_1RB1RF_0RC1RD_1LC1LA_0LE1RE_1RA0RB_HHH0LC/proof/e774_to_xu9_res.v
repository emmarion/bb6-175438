(* 18 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_r14_win c7_to_e531_head d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e15_to_e17_bval e221_to_e308_gate
 e225_to_e226_exit e22_aend_to_aend e28_to_e28_merge e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e772_bounds_to_bounds e774_to_e775_base
 e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e774_clock.
Import lin3e774_residue.
Local Open Scope Z_scope.
(* At each step the remaining height decreases, while the difference
   from the threshold is multiplied by four. *)
Definition clock p x (t n:nat) T :=
 (t+n=p)%nat /\ scale t<=8*scale n-15*T /\
 15*T-8*scale n=scale t*(15*x-8*scale p).
Definition digits p h x :=
 (3*h+4<=p)%nat /\
 exists d z, x=d+z*scale (S (S h)) /\ marginSize p<d /\
 d+marginSize p<scale (S (S h)) /\ marginSize p<scale h.
Lemma first_clock p x : 15*x<8*scale p -> clock p x 0 p x.
Proof. intro H. unfold clock. change (scale 0) with 1. repeat split;lia. Qed.
Lemma next_clock p x t n T : clock p x t (S n) T ->
 clock p x (S t) n (4*T-2*scale (S n)).
Proof.
 intros (P & D & E). unfold clock. rewrite (scaleS n) in D,E |- *.
 rewrite (scaleS t). repeat split;lia.
Qed.
(* After the first step the correction is a geometric sum with
   ratio sixteen. This also describes the low digits of the price. *)
Lemma clock_stage p x t n T : (t+n=p)%nat ->
 15*T-8*scale n=scale t*(15*x-8*scale p) ->
 if Nat.eqb t 0 then T=x else
 exists m,1<=m /\ T+scale (S (S n))*m=scale t*x+2*scale (S n).
Proof.
 intros <- E. destruct t as [|t].
 - change (scale 0) with 1 in E. cbn [Nat.add] in E. cbn. lia.
 - pose proof (lin3r14_win.inv15_ok t) as G. unfold lin3r14_win.pw in G. fold (scale t) in G.
   exists (1-8*lin3r14_win.inv15 t). split.
   + pose proof (scale_pos t). nia.
   + rewrite scale_add in E. repeat rewrite scaleS in E. repeat rewrite scaleS.
     pose proof (f_equal (Z.mul (scale n)) G) as F. nia.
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
 intros (P & d & z & E & D & B & R) C N Neg.
 destruct C as (J & F & Eq). pose proof (clock_stage _ _ _ _ _ J Eq) as M.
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
(* A nonnegative price has a nonnegative seed on either side of the
   threshold. At positive time the same residue starts the climb. *)
Lemma price_stage p x t n M T :
 (t+n=p)%nat -> 15*T-8*scale n=scale t*(15*x-8*scale p) ->
 (M<=S p+t)%nat -> 0<=T<scale (S M) ->
 0<=x /\ (if Nat.eqb t 0 then T=x else ClimbAt p (S p) (Z.to_N x) t n M (Z.to_N T)).
Proof.
 intros H Eq J [U V]. pose proof (clock_stage _ _ _ _ _ H Eq) as A. destruct t as [|t].
 - change (T=x) in A. cbn. lia.
 - destruct A as (m & L & E).
   assert (X:0<=x).
   { rewrite (scaleS (S n)) in E. pose proof (scale_pos (S n)). pose proof (scale_pos (S t)). nia. }
   split;[exact X|]. split;[exact H|]. split;[exact J|]. split.
   + apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact V.
   + exists (Z.to_N m),0%N. apply N2Z.inj.
     rewrite !N2Z.inj_add,!N2Z.inj_mul,!Z2N.id,!p4_NZ by lia. unfold scale in E. lia.
Qed.
(* the register of every size 3..W lands on a full word at the value T *)
Definition landable W (T:N) := forall M,(3<=M<=W)%nat -> (T<p4 (S M))%N -> exists Z0,landF M (Z.of_N T)=Some Z0.
(* what the descent needs of a seed, weaker than `good` *)
Definition goodL p h x := digits p h x /\ 0<=x /\ slope p h (Z.to_N x) /\ slope p h (Z.to_N (x+scale (S (S p)))) /\ landable (S p) (Z.to_N x).
Lemma good_L p h x : good p h x -> goodL p h x.
Proof.
 intros (D & X & A & B). refine (conj D (conj X (conj (ready_slope _ _ _ A) (conj (ready_slope _ _ _ B) _)))).
 destruct A as (_ & _ & _ & Mod & Ok & _). intros M L U. eexists. exact (landF_gen M _ Mod U (lin3e22_climb.short_word (S p) M _ (proj2 L) Ok)).
Qed.
Definition start_ok p h x := slope p h (Z.to_N x) /\ landable (S p) (Z.to_N x).
Definition seed p h x := digits p h x /\ (0<=x -> start_ok p h x).
Lemma seed_of (G:nat->nat->Z->Prop) (enough:forall p h x,G p h x -> goodL p h x) p h x :
 digits p h x /\ (0<=x -> G p h x) -> seed p h x.
Proof.
 intros [D A]. split; [exact D|]. intro X.
 destruct (enough _ _ _ (A X)) as (_ & _ & S & _ & En). exact (conj S En).
Qed.
Theorem rs_land p h x t n M T :
 seed p h x -> clock p x t n T -> (3<=M<=S p+t)%nat -> 0<=T<scale (S M) -> exists W, Land M T W.
Proof.
 intros [D Seed] C Bound U. pose proof (clock_left _ _ _ _ _ _ D C (proj1 U)) as Left.
 destruct C as (P & _ & E).
 destruct (price_stage p x t n M T P E (proj2 Bound) U) as [X R].
 destruct (Seed X) as [A En].
 assert (H:(Z.to_N T<p4 (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact (proj2 U)).
 destruct t as [|t].
 - change (T=x) in R. subst T. destruct (En M ltac:(lia) H) as [Z0 F].
   rewrite Z2N.id in F by lia. exists Z0. exact (landF_ok M x _ ltac:(lia) F).
 - destruct (slope_later p h (S t) n M (Z.to_N T) _ A ltac:(lia) ltac:(lia) R) as [F1 F2].
   pose proof (landF_gen _ _ F1 H F2) as O. rewrite Z2N.id in O by lia.
   eexists. exact (landF_ok M T _ ltac:(lia) O).
Qed.
Lemma first_landing p h x M :
 0<=x -> slope p h (Z.to_N x) -> landable (S p) (Z.to_N x) ->
 (3<=M<=S p)%nat -> 8*scale p<=15*x -> x<scale (S M) -> closed h p M (Z.to_N x).
Proof.
 intros X (H & Size & Sz & Mod & Digit & Ok) En L Low Hi.
 assert (U:(Z.to_N x<p4 (S M))%N) by (apply N2Z.inj_lt; rewrite Z2N.id,p4_NZ by lia; exact Hi).
 destruct (En M L U) as [Z0 Hit].
 refine (climb_entry p h h M _ Z0 ltac:(lia) ltac:(lia) (proj2 L) Sz Mod Digit Ok _ U Hit).
 apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by lia. exact Low.
Qed.
End lin3e774_land.

Module lin3e774_tail.
Import lin3r_rules lin3t_round lin3k_phi lin3d25_train lin3s7_blk lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e22_climb lin3e28_merge
 lin3e774_residue lin3e774_clock lin3e774_switch lin3e774_land.
Local Open Scope N_scope. Local Open Scope Z_scope.
(* The head either survives the train or is lowered once. Lowering
   adds one register modulus and accounts for one marked cell. *)
Definition train_end (hb:bool) h M n w G :=
 exists u W, NF u /\ W=(u++repCA (h-1))++[pB;pDp;pB] /\
 okG W /\ length W=(M+n)%nat /\ (1<=idx W)%N /\
 Ev W=absT (if hb then Ev w else Ev w+scale (S M)) G (dtsN n) /\
 forall l c rr, exists b,
 (N.of_nat b+cellsW W+(if hb then 0 else 1)=N.of_nat c+cellsW w+absQ G (dtsN n))%N /\
 cfgR l c (reg true w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN n)) rr) -[tm]->*
 cfgR l b (reg hb W) (tc t1 *> [S0]^^2 *> rr).
Definition through := train_end false.
(* the full word is lowered at once, and then runs through the train, when the run of the lowered word is known *)
Lemma through_run h M n w G :
 (1<=n)%nat -> (2<=M)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 aim w G<= -(5*Z.of_nat M+8) -> 0<=aim w G+scale (S M) -> let Y:=Z.to_N (aim w G+scale (S M)) in
 closed h n M Y -> through h M n w G.
Proof.
 intros N0 Big K Len I H Room Pos Y [Cl (u & Nu & Form)].
 destruct (switch_run M w G ltac:(lia) K Len I H Room) as (D & U & B & Jump).
 destruct (top_ok M ltac:(lia)) as (Ok & LW & _ & IW).
 set (g:=(G-debit M w)%N) in *. set (W:=topWord M) in *.
 assert (H6:(6<=g)%N) by (unfold g;lia).
 assert (A:aim W g=Z.of_N Y) by (unfold Y;rewrite Z2N.id by exact Pos;exact U).
 pose proof (Cl W g (Ev W) H6 A) as Run. set (Zf:=ZF n M Y) in *.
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
End lin3e774_path.

Module lin3e775_bill.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_ddj lin3e17_law lin3e17_bval
 lin3e27_merge lin3e774_residue.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition afterValue n Y := scale n*(Y+6*Z.of_N (LpN n)-6)-cK n.
(* The modulus disappears from the final value. The remaining height
   and the price determine both the value and the token. *)
Definition shortE n T := 12-32*afterValue n T.
Definition shortToken n T := shortE n T+Z.of_N (qK (n-1))-T+2*Z.of_nat n+16.
Definition bill q n T i m :=
 let L:=(q+n+3)%nat in
 (i<LpN L)%N /\ 3*Z.of_N i+Z.of_N m+5=shortToken n T /\
 psi (FE L tE) i=shortE n T-4*Z.of_nat L-8.
Lemma bill_exact q n T hb u b :
 NF u -> (length u+3=q+n)%nat -> okG (wEof hb u) ->
 Ev (u++[pB;pDp;pB])=afterValue n (T+(Z.of_nat (hdd hb)+1)*scale (S q)) ->
 Z.of_N b+Z.of_N (cellsW (u++[pB;pDp;pB]))+Z.of_nat (hdd hb)=
 Z.of_N (qK (n-1))-T-2*Z.of_nat q-2 ->
 bill q n T (idx (wEof hb u)) (b+9).
Proof.
 intros N0 L K V C.
 pose proof (Ev_wE hb u N0) as A. rewrite V in A.
 replace (S (length u)) with (q+n-2)%nat in A by lia.
 assert (J:length (wEof hb u)=(q+n+3)%nat) by (rewrite wE_length;lia).
 pose proof (cells_wE hb u N0) as D.
 pose proof (idx3 _ (okG_fex _ K)) as B. rewrite J in B.
 pose proof (psiE_Ev _ _ K J) as F.
 pose proof (proj1 (proj2 (okG_blk _ K))) as I. rewrite J in I.
 assert (Shift:scale n*scale (S q)=64*scale (q+n-2)).
 { rewrite <-scale_add. replace (n+S q)%nat with (3+(q+n-2))%nat by lia.
   rewrite scale_add. reflexivity. }
 assert (End:Ev (wEof hb u)=shortE n T).
 { unfold shortE,afterValue in *. fold (scale (q+n-2)) in A.
   pose proof (f_equal (Z.mul (Z.of_nat (hdd hb)+1)) Shift). nia. }
 unfold bill,shortToken. split;[exact I|]. split;lia.
Qed.
End lin3e775_bill.

Module lin3e775_finish.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs
 lin3e17_val lin3e17_ddj lin3e17_law lin3e22_climb lin3e22_aend lin3e774_residue lin3e774_switch lin3e775_bill.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition post q n v i m g l rr :=
 cfgR (ls l [2%nat;Z.to_nat v]) (N.to_nat m)
  (enc (fst (phiFN (FE (q+n+3) tE) i))) (tc tE *> [S0]^^(N.to_nat (g-4)) *> rr).
Definition live n hb w G c v l rr :=
 cfgR (ls l [2%nat;Z.to_nat v]) c (reg hb w)
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN n)) rr).
(* The top representative crosses the train with its head unchanged. *)
Lemma direct_end h q n w G :
 (2<=q)%nat -> okG w -> length w=q -> (1<=idx w)%N -> (6<=G)%N ->
 0<=aim w G -> closed h n q (Z.to_N (aim w G)) -> lin3e774_tail.train_end true h q n w G.
Proof.
 intros Big K L I D Pos [Run (u & Nu & Form)].
 pose proof (Run w G (Ev w) D ltac:(rewrite Z2N.id by lia;reflexivity)) as Full. rewrite Form in Full.
 set (W:=(u++repCA (h-1))++[pB;pDp;pB]) in *.
 destruct (e17_absorb q w G _ _ _ true 0inf 0 0inf Big K L I Full) as (Kw & Len & Iw & V & _).
 rewrite dtsN_length in Len.
 exists u,W. split;[exact Nu|]. split;[reflexivity|]. split;[exact Kw|].
 split;[exact Len|]. split;[exact Iw|]. split;[exact V|].
 intros l c rr. destruct (e17_absorb q w G _ _ _ true l c rr Big K L I Full) as (_ & _ & _ & _ & b & B & R).
 exists b. rewrite N.add_0_r. exact (conj B R).
Qed.
End lin3e775_finish.

Module lin3v04_land.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e17_val lin3e19_can lin3e774_residue lin3e17_abs lin3e22_climb lin3e28_merge lin3e772_res
 lin3e774_clock lin3e774_land lin3e774_ready.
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
Definition shortCost q n T :=
 let P:=(q+n+3)%nat in
 shortE n T-4*Z.of_nat P-8-psi (FE P tE) 0+Z.of_nat (cOv P).
Lemma short_walk q n T v i m g Bs l R :
 bill q n T i m -> (4100<=g)%N ->
 6<=v -> shortCost q n T<=Z.of_N g-4 ->
 5<=shortToken n T /\
 post q n v i m g (ls l (btoks Bs)) (den R 0inf) -[tm]->+
 Walk l (Z.to_N v::Bs) (Z.to_N (shortToken n T))
 (sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q n T))::R).
Proof.
 intros (I & C & F) Hg V Room.
 set (P:=(q+n+3)%nat) in *.
 assert (B:shortToken n T=Z.of_N (5+3*i+m)).
 { lia. }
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
 lin3e774_residue lin3e774_switch lin3e774_tail lin3e775_bill lin3e775_finish.
Local Open Scope N_scope. Local Open Scope Z_scope.
Theorem finish_train p h q n T hb w G c v :
 (2<=h<n)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 (2<=q)%nat -> (q+n<=2*p+1)%nat ->
 (6<=G)%N -> aim w G=T+scale (S q) -> train_end hb h q n w G ->
 Z.of_nat c+Z.of_N (cellsW w)+Z.of_N G= -T-2*Z.of_nat q-6 ->
 exists i m,bill q n T i m /\ forall g l rr,(4100<=g)%N ->
 live n true w G c v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Proof.
 intros H Size Big Cap D A (u & W & Nu & Form & Kw & Len & Iw & V & Walk) B.
 subst W. set (W:=(u++repCA (h-1))++[pB;pDp;pB]) in *.
 destruct (Walk 0inf c 0inf) as (b & C & _).
 assert (Cost:Z.of_nat b+Z.of_N (cellsW W)+Z.of_nat (hdd hb)=
    Z.of_N (qK (n-1))-T-2*Z.of_nat q-2).
 { rewrite absQ_G in C by lia. destruct hb;cbn [hdd] in *;lia. }
 assert (Space:(4*N.of_nat (q+n)+7<=4^N.of_nat h)%N) by lia.
 pose proof (n1_big n h _ W G b H Space Len ltac:(clear - C;destruct hb;lia)) as Enough.
 destruct (tail_run _ h hb u (proj1 H) Space Nu Len) as (Nf & Lf & O & Step).
 exists (idx (wEof hb (u++repCA (h-1)))),(N.of_nat b+9)%N. split.
 - refine (bill_exact q n T hb (u++repCA (h-1)) (N.of_nat b) Nf Lf O _ _).
   + rewrite absT_G in V by lia. unfold aim in A. unfold afterValue,scale in *.
     fold W. rewrite V. clear - A. destruct hb;cbn [hdd];nia.
   + rewrite nat_N_Z. exact Cost.
 - intros g l rr M.
   destruct (Walk (ls l [2%nat;Z.to_nat v]) c (Dd *> [S0]^^(N.to_nat g) *> rr))
      as (a & Price & Path).
   replace a with b in Path by lia.
   eapply evstep_progress_trans;[exact Path|].
   exact (Step b g (ls l [2%nat;Z.to_nat v]) rr Enough M).
Qed.
End lin3e777_bill.

Module lin3xu2_seed.
(* Numbers only.
   `windowed P h x`: the price's residue premise, once for all seeds: the digit form of 24X - A and the window test of A mod 4^(h+2).
   Every seed 24X - A + z 4^(h+2) then has the digit form and is `good` when nonnegative (window_seed).
   Shifting the seed preserves the clock equation. Strip j of the
   cascade is strip j-1 at a lowered price.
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
Lemma raise_nonneg j : forall r,0<=raise r j.
Proof. induction j as [|j IH];intro r;cbn [raise];[lia|]. pose proof (IH (r-1)%nat). pose proof (scale_pos (S r)). lia. Qed.
Lemma raise_last j : forall r,(j<=r)%nat -> raise r (S j)=raise r j+2*scale (S (r-j)).
Proof.
 induction j as [|j IH];intros r H.
 - cbn [raise]. rewrite Nat.sub_0_r. ring.
 - change (raise r (S (S j))) with (2*scale (S r)+raise (r-1) (S j)). rewrite IH by lia. cbn [raise].
   replace (r-1-j)%nat with (r-S j)%nat by lia. ring.
Qed.

Lemma clock_shift p x t n T s : clock p x t n T -> 15*(x+s)<8*scale p -> clock p (x+s) t n (T+scale t*s).
Proof.
 intros (P & D & E) H. pose proof (scale_pos t) as Q.
 split;[exact P|]. split;nia.
Qed.
Lemma clock_slope p x t n T s : clock p x t n T -> (8*scale p<=15*(x+s) <-> 8*scale n<=15*(T+scale t*s)).
Proof. intros (_ & _ & E). pose proof (scale_pos t) as Q. split;intro H;nia. Qed.

Lemma seek_le n : forall T v,(fst (fst (seek n T v))<=n)%nat.
Proof. induction n as [|n IH];intros T v;cbn [seek];[cbn;lia|]. destruct (T <? 0);[cbn;lia|]. pose proof (IH (4*T-2*scale (S n)) (v+3*T)). lia. Qed.
End lin3xu2_seed.

Module lin3xu2_seek.
(* At the first negative price either drop to the next register
   or lower the head in place. Both operations preserve the label. *)
Import lin3r_rules lin3t_round lin3b1_jump lin3d25_train lin3s7_blk lin3e15_psi lin3e17_word lin3e17_val lin3e774_switch lin3e35_cst lin3e774_residue
 lin3e775_drop lin3e775_base lin3e774_clock.
Local Open Scope Z_scope.
Definition halted p h x r n T v :=
 let t:=(p-n)%nat in let q:=(r+t)%nat in
 (h<n<=p)%nat /\ clock p x t n T /\ T< -marginSize p /\ 6<=v /\ 6<=reserve q T /\
 aim (childWord q) (Z.to_N (reserve q T))=T+scale (S q).
Lemma reserve_big p q T : (q<=2*p)%nat -> T< -marginSize p -> 6<=reserve q T.
Proof. intros H N0. pose proof (kapG_le 3 q). unfold reserve. unfold marginSize in N0. lia. Qed.

(* Drop the head without consuming a marker. The price gains one
   register modulus while the label and remaining train stay the same. *)
Lemma wrap_now p q a b G n : (1<=q<=2*p)%nat -> (2<=a<=LpN (S q))%N -> (6<=G)%N ->
 lowAim q a G< -marginSize p ->
 exists i j g,(2<=i<=LpN (S q))%N /\ (6<=g)%N /\
 lowAim q i g=lowAim q a G+scale (S (S q)) /\ label i j=label (at_head q true a) b /\
 forall l rr,pos q (at_head q true a) b G n l rr -[tm]->* pos q i j g n l rr.
Proof.
 intros Big H F Neg. unfold marginSize in Neg.
 destruct (low_represent q a G H) as (w & K & L & I & E & Reg & A).
 destruct (switch_run (S q) w G ltac:(lia) K L I F ltac:(lia)) as (D & U & _ & Jump).
 destruct (top_ok (S q) ltac:(lia)) as (Kw & Lw & X & Iw).
 destruct (low_word q _ Kw Lw Iw) as (Bd & New & V).
 exists (idx (topWord (S q))+1)%N,(3*lowering (S q) w+b)%N,(G-debit (S q) w)%N.
 split;[exact Bd|]. split;[lia|]. split;[|split].
 - rewrite <-A,<-U. unfold lowAim,aim. lia.
 - unfold label,at_head,lowering. rewrite X. pose proof (LpN_pos (S q)). lia.
 - intros l rr. unfold pos. rewrite (Reg true). specialize (New false). cbn [at_head] in New. rewrite New. replace (N.to_nat (3*lowering (S q) w+b)) with (3*N.to_nat (lowering (S q) w)+N.to_nat b)%nat by lia.
   apply Jump.
Qed.
End lin3xu2_seek.

Module lin3xu9_res.
(* At each width the price has two possible representatives. Use the
   first while the clock is nonnegative. At the first negative tick,
   add one register modulus and finish the remaining train in one climb. *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d28_dd lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_abs lin3e17_val lin3d27_death
 lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock lin3e774_land lin3e774_tail
 lin3e775_bill lin3e775_finish lin3xu2_seed lin3e22_climb lin3e774_ready lin3e774_path lin3v04_land.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Definition shifted p h x r :=
 (2<=h /\ h<r<=S p)%nat /\ seed p h x /\
 (0<=x+scale (S r) -> start_ok p h (x+scale (S r))).
Lemma rs_low p h x r t n M T :
 shifted p h x r -> clock p x t n T -> M=(r+t)%nat -> (h<=n)%nat ->
 8*scale n<=15*(T+scale (S M)) -> T<0 -> 0<=T+scale (S M) /\ closed h n M (Z.to_N (T+scale (S M))).
Proof.
 intros (R & Seed & Next) (P & _ & Eq) E L B Neg.
 pose proof (scale_pos n) as N0. split; [lia|].
 assert (W:scale (S M)=scale t*scale (S r)) by (rewrite <-scale_add;f_equal;lia).
 destruct (price_stage p (x+scale (S r)) t n M (T+scale (S M)) P
    ltac:(rewrite W;nia) ltac:(lia) ltac:(lia)) as [X A].
 destruct (Next X) as [Sl En]. destruct t as [|t].
 - change (T+scale (S M)=x+scale (S r)) in A. rewrite A in B |- *.
   replace n with p in * by lia. replace M with r in * by lia.
   exact (first_landing p h (x+scale (S r)) r X Sl En ltac:(lia) B ltac:(lia)).
 - destruct Sl as (H & J & Sz & Mod & Dig & Win).
   assert (Low:(8*p4 n<=15*Z.to_N (T+scale (S M)))%N).
   { apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by lia. exact B. }
   destruct (climb_from p (S p) h h 1 _ ltac:(lia) ltac:(lia) ltac:(lia)
           ltac:(lia) ltac:(lia) Mod Dig Win (S t) n M _ A Low ltac:(lia) L) as [C Form].
   exact (conj (absF_CL n M _ ltac:(lia) C) Form).
Qed.
Lemma aim_size w g M : length w=M -> aim w g<scale (S M).
Proof.
 intros <-. pose proof (Tv_bnd w) as B. unfold aim,Ev,scale.
 rewrite <-p4_NZ. lia.
Qed.
Theorem run_width p h x r : shifted p h x r ->
 forall n t M w g, clock p x t n (aim w g) -> M=(r+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=g)%N ->
 8*scale n<=15*(aim w g+scale (S M)) -> through h M n w g.
Proof.
 intros Sh. pose proof Sh as (Size & Sd & _). pose proof (proj1 Sd) as Dig.
 induction n as [|n IH];intros t M w g C E L K Len I H B;[lia|].
 pose proof (proj1 C) as Tot.
 destruct (Z_lt_ge_dec (aim w g) 0) as [Neg|Pos].
 - pose proof (far_enough _ _ _ _ _ _ Dig C L Neg) as Gap. unfold marginSize in Gap.
   destruct (rs_low p h x r t (S n) M _ Sh C E L B Neg) as [Pos Cl].
   exact (through_run h M (S n) w g ltac:(lia) ltac:(lia) K Len I H ltac:(lia) Pos Cl).
 - assert (A:0<=aim w g) by lia.
   destruct (rs_land p h x t (S n) M _ Sd C ltac:(lia) (conj A (aim_size w g M Len))) as [Z Hit].
   assert (Big:(2<=M)%nat) by lia.
   destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & V).
   pose proof (clock_left _ _ _ _ _ _ Dig C A) as Left.
   assert (G6:(10<=6*LpN n)%N).
   { destruct n;[lia|]. rewrite LpN_S. pose proof (LpN_pos n). lia. }
   assert (Y:aim Z (6*LpN n-4)=4*aim w g-2*scale (S n)).
   { unfold aim in *. unfold scale. pose proof (pow4_L n). lia. }
   apply (absorb_one h M n w g Z Big K Len I H Hit).
   refine (IH (S t) (S M) Z (6*LpN n-4)%N _ ltac:(lia) ltac:(lia) Ok Lz Iz ltac:(lia) _).
   + rewrite Y. exact (next_clock _ _ _ _ _ C).
   + rewrite Y,(scaleS (S M)). rewrite (scaleS n) in B |- *. lia.
Qed.
(* At full width the second representative is too large to be an
   initial landing, but its low digits still determine the climb. *)
Theorem run_full p h x w G :
 goodL p h x -> clock p x 0 p (aim w G) ->
 okG w -> length w=S p -> (1<=idx w)%N -> (6<=G)%N -> through h (S p) p w G.
Proof.
 intros (D & X & Sl & Sl2 & En) C K Len I H. pose proof (proj1 D) as Size.
 pose proof (proj1 Sl) as H2.
 assert (Sh:shifted p h x (S p)).
 { split; [lia|]. split; [exact (conj D (fun _ => conj Sl En))|].
   intros _. split; [exact Sl2|]. intros M L U. exfalso.
   apply N2Z.inj_lt in U. rewrite Z2N.id,p4_NZ in U by (pose proof (scale_pos (S (S p)));lia).
   assert (scale (S M)<=scale (S (S p))) by (unfold scale;apply Z.pow_le_mono_r;lia).
   unfold scale in *. lia. }
 refine (run_width p h x (S p) Sh p 0 (S p) w G C ltac:(lia) ltac:(lia) K Len I H _).
 rewrite (scaleS (S p)),(scaleS p). pose proof (scale_pos p). destruct C as (_ & _ & A). change (scale 0) with 1 in A. lia.
Qed.
End lin3xu9_res.

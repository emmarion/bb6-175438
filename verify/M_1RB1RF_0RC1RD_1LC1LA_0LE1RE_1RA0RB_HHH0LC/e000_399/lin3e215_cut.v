From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e107_cfold lin3e190_merge lin3e191_boundary lin3e194_cut lin3e212_edge.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e213_pair lin3e126_foldz lin3e214_end lin3e82_tok lin3e93_sweep lin3e213_train.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition boundary F U B l r :=
 let j:=stopAt F U in let h:=remGap F U in
 scene F j l (B-(cellsFN F j+h)) h r.
Definition Result F U B :=
 let j:=stopAt F U in let h:=remGap F U in
 let d:=deficit F U in
 cutoff F j h U /\
 mass F j (B-(cellsFN F j+h)) h=B /\
 (Z.of_N (usedFN F j j)-Z.of_nat h=d)%Z /\
 ((d<=0)%Z /\ j=0%N /\ Z.of_nat h=(-d)%Z \/
  (0<d)%Z /\ (1<=j)%N /\ h<=3 /\ (N.of_nat h<usedFN F j 1)%N).
Theorem to_boundary F U B s n g l r :
 famOK F -> (s<=maxSN F)%N -> offset F s g=U -> mass F s n g=B ->
 Result F U B /\ scene F s l n g r -[tm]->* boundary F U B l r.
Proof.
 intros K S1 E M.
 assert (T:(U<=psi F (maxSN F))%Z).
 { pose proof (lin3e194_cut.increasing F s _ K (N.le_refl _) S1).
   unfold offset in E. lia. }
 destruct (exact_stop _ _ K T) as (C & D & H).
 split;[|exact (land _ _ _ _ _ _ _ l r B K C S1 E M)].
 unfold Result. cbv zeta. split;[exact C|].
 pose proof (cutoff_le F U _ _ s K C ltac:(unfold offset in E;lia)).
 destruct C as (A & O & J).
 split.
 - unfold mass in M |- *. unfold offset,psi in O,E. lia.
 - split;[exact D|]. unfold offset in O. unfold deficit.
   destruct H as [Z0|[I Y]].
   + rewrite Z0 in O |- *. left. lia.
   + right. pose proof (single_limit F _ K (conj I A)).
     destruct J as [J|J];[lia|].
     pose proof (lin3e194_cut.increasing F 0 (stopAt F U-1) K ltac:(lia) ltac:(lia)). lia.
Qed.
Definition familyO z := FO (S z) tE.
Definition posO z V y := (nextV z V y+bias [0%nat] (S z) tE)%Z.
Definition massO p B y := B+trainMass p+(10+y).
Lemma enough p q : 10<=p /\ p<=q<=2*p ->
 (toll (p+q)+Z.of_nat (12*S (p+q)) <=p4 p)%Z.
Proof.
 intros (A & B). pose proof (scale_square _ A).
 unfold toll,mdeZ. rewrite Nat2Z.inj_mul,!Nat2Z.inj_succ,!Nat2Z.inj_add.
 change (Z.of_nat 12) with 12%Z. nia.
Qed.
Definition pay z := Z.to_nat (toll z).
Lemma choose p q V y :
 10<=p /\ p<=q<=2*p -> bres V=2 ->
 (2<=V)%Z -> (2*(V+2)<=3*p4 (p+q))%Z -> (p4 p<=Z.of_nat y)%Z ->
 let z:=p+q in let k:=pay z in
 k+12*S z<=y /\ (12*Z.of_nat (S z)<=nextV z V k)%Z /\
 vendV (KE,[],z,V) (N.of_nat k) =
 Some (KE,[0],S z,nextV z V k).
Proof.
 intros A R H U Y z k.
 destruct (price _ _ A) as (P & T). pose proof (enough _ _ A) as D.
 fold z in P,T,D,U.
 assert (X:(0<=toll z)%Z) by (unfold toll,mdeZ;nia).
 assert (E:Z.of_nat k=toll z) by (unfold k,pay;lia).
 split;[lia|]. split;[unfold nextV,dvValue;lia|].
 unfold vendV,lval. rewrite R,nat_N_Z. change (hv []) with 0%Z.
 unfold toll in P,D,E. unfold nextV,dvValue. assert (1<=z) by (unfold z;lia).
 repeat match goal with |- context[(?a <=? ?b)%Z] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
 reflexivity.
Qed.
Definition stopO q p d B l y r :=
 boundary (familyO (p+q)) (posO (p+q) (trainOut q p d) y) (massO p B y) l r.
Definition testO q p d B y :=
 Result (familyO (p+q)) (posO (p+q) (trainOut q p d) y) (massO p B y).
Theorem dv_stop q p d B l y r last :
 10<=p /\ p<=q<=2*p ->
 (2*value q d < 3*p4 q)%Z -> (p4 p<=Z.of_nat y)%Z ->
 tailState q p d B l (endpart y r) last ->
 testO q p d B y /\ last -[tm]->* stopO q p d B l y r.
Proof.
 intros A H G (R & U & X & n & L & E & M & ->).
 set (z:=p+q) in *. set (V:=trainOut q p d) in *.
 set (k:=pay z). set (b:=y-k).
 pose proof (upper q p d A H) as T.
 destruct (choose _ _ _ _ A R ltac:(pose proof (four_pos 0);lia) T G) as (Y & P & D).
 fold z k in Y,P,D. assert (Y0:k+b=y) by (unfold b;lia).
 assert (RX:Rep (KE,[],z,V) X 2).
 { split;[intro F;rewrite F in L;cbn in L;unfold z in *;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh. change (hv []) with 0%Z. lia. }
 destruct (vendVC_ok _ _ _ D _ _ RX l n ([S0]^^b *> r)) as (W & J & m & F & X1 & C).
 rewrite Nat2N.id in X1,C. cbn [clS] in C.
 destruct F as (NE & LW & HH & EW).
 unfold Eh in EW. change (hv [0]) with 0%Z in EW.
 assert (W1:data KE [0] (S z) (nextV z V y) (massO p B y) W m (N.to_nat J+b)).
 { split;[exact NE|]. split;[exact HH|]. split;[exact LW|].
   split;[split;rewrite LW;unfold b;lia|]. split.
   - unfold nextV in *. lia.
   - unfold full,massO. lia. }
 destruct (discard KE [0] (S z) (nextV z V y) (massO p B y) W m (N.to_nat J+b) l r
    ltac:(discriminate) W1) as (s & t & h & K & J1 & O & M1 & X2).
 destruct (to_boundary _ _ _ _ _ _ l r K J1 O M1) as (Z0 & X3).
 split;[exact Z0|]. unfold packet in X2. rewrite zsplit in X2.
 unfold endpart. rewrite <-Y0 at 1. rewrite zsplit.
 eapply evstep_trans;[exact X1|]. exact (evstep_trans _ _ _ _ X2 X3).
Qed.

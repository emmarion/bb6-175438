From L3 Require Import d18_to_d26_hand e0_to_e0_fastphi e15_to_e17_bval e35_to_e702_origin e774_to_e775_base e9_to_e16_pi.
From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_word.
Import lin3r_rules lin3b1_jump lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import lin3e774_residue lin3e774_switch lin3e35_hcr lin3e775_base.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition nextG n := (6*LpN n-4)%N.
Theorem head_mark q n a b G W :
 let T:=lowAim q a G in
 (1<=q)%nat -> (1<=n)%nat -> (2<=a<=LpN (S q))%N -> (6<=G)%N ->
 Land (S q) T W ->
 exists i j, (2<=i<=LpN (S (S q)))%N /\
 lowAim (S q) i (nextG n)=4*T-2*scale (S n) /\
 label i j=label a b+3*T /\
 forall hb l rr,pos q (at_head q hb a) b G (S n) l rr -[tm]->+
             pos (S q) (at_head (S q) hb i) j (nextG n) n l rr.
Proof.
 intros T Q N0 H D Hit.
 destruct (low_represent q a G H) as (w & K & L & I & E & Reg & V).
 destruct (Land_props (S q) T W ltac:(lia) Hit) as (Ok & LW & IW & Val).
 destruct (low_word (S q) W Ok LW IW) as (Bounds & New & Eq).
 pose proof (LpN_ge5 n N0) as B.
 assert (Run:forall hb l rr, exists v,
  (N.of_nat v+cellsW W=b+cellsW w+G+4)%N /\
  pos q (at_head q hb a) b G (S n) l rr -[tm]->+
    pos (S q) (at_head (S q) hb (idx W+1)) (N.of_nat v) (nextG n) n l rr).
 { intros hb l rr. fold T in V. rewrite <-V in Hit.
   destruct (mark (S q) hb w W G (N.to_nat (6*LpN n)) l (N.to_nat b)
     (trainR (map N.to_nat (dtsN n)) rr) K L ltac:(lia) I D ltac:(lia) Hit)
      as (v & C & R).
   exists v. rewrite N2Nat.id in C. split;[exact C|].
   unfold pos,nextG. rewrite Reg,New,Nat2N.id. cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq.
   replace (N.to_nat (6*LpN n)-4)%nat with (N.to_nat (6*LpN n-4)) in R by lia.
   exact R. }
 destruct (Run false 0inf 0inf) as (v & Cost & _).
 exists (idx W+1)%N,(N.of_nat v). split;[exact Bounds|]. split.
 - unfold lowAim at 1. unfold nextG,scale. pose proof (pow4_L n). lia.
 - split.
   + pose proof (idx3 w (okG_fex w K)) as X. pose proof (idx3 W (okG_fex W Ok)) as Y.
     fold T in V. unfold aim in V. unfold label. lia.
   + intros hb l rr. destruct (Run hb l rr) as (u & C & R).
     replace v with u by lia. exact R.
Qed.

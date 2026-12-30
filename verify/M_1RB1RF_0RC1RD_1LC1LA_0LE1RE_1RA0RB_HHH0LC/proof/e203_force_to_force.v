(* 1 former file, as a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand e112_to_e216_room e121_to_e202_path e131_to_f79_base e136_to_e608_balance e137_to_e293_walk
 e15_to_e17_bval e17_to_e54_endl e201_to_e203_parent e210_to_e690_price e37_to_e127_toti e50_to_e87_run e51_to_e107_sweep e53_to_e231_rear
 e56_to_e84_odd e74_to_e91_irr e74_to_e96_ind e84_to_e734_frozen e93_to_e191_boundary r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e203_force.
Import List lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e35_kap lin3e96_ind lin3e17_any lin3e82_word lin3e17_val
 lin3e51_wakef lin3e107_frzv lin3e107_cfold lin3e116_abs lin3e126_frz2 lin3e131_tgw lin3e136_gap lin3e197_turn
 lin3e197_dash lin3e197_span lin3e72_ind lin3e91_irr lin3e112_cls lin3e200_gap lin3e200_size lin3e112_join
 lin3e201_budget lin3e201_absorb lin3e201_law lin3e201_apply lin3e202_path lin3e203_parent
 lin3e203_ret lin3e212_upper lin3e213_train lin3e216_room lin3e611_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4 Lp.
(* The irregular K1 contact leaves exactly the short train of the
   one-blank V contact, with head zero and one more pair of digits. *)
Lemma front_train t I :
 let p:=front t-1 in
 20<=t -> bres I=2 -> (8*p4 p<=I)%Z ->
 exists V, (12*Z.of_nat (sizeV t)<=V)%Z /\
 StepOKC (K1,[0],4*t+7,I) (bare_frozen (front t) (needed t)) (frozenLen t) (KV,[0],sizeV t,V).
Proof.
 intros p H M Low.
 destruct (layout _ H) as (K & Y & A & E & F). fold p in K,A,F.
 assert (D:p=3*t+6) by (unfold p,front;lia).
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (p4_Lp p) as LP. rewrite fourS in LP.
 set (J:=(4*I+5-Z.of_nat (6*Lp p))%Z).
 exists (64*trv p J+80)%Z. split.
 - unfold sizeV. pose proof (trv_credit p J (2+12*Z.of_nat (7*t+17)) ltac:(lia) ltac:(unfold J;lia)). lia.
 - assert (C:needed t+fzcl (front t)=8*Lp p+4*front t+12).
   { rewrite fzcl_eq,E. cbn [rl rtl] in F |- *. unfold front. lia. }
   replace (frozenLen t) with (8*Lp p+4*front t+19) by (unfold frozenLen;rewrite frozen_cells;lia).
   replace (sizeV t) with (endSize (S (4*t+7)) p) by (unfold sizeV,endSize;lia).
   eapply live_train with (room:=6*Lp p-3);[lia|reflexivity|unfold J;lia|exact C|].
   assert (EZ:forall r,bare_frozen (front t) (needed t) r = fzV Y ([S1] *> [S0]^^(needed t+0) *> r)).
   { intro r. unfold bare_frozen,fzB,fzV. rewrite E. reflexivity. }
   unfold LandsAll,lval,J. rewrite M. change (hv [0]) with 0%Z. rewrite Z.mul_0_l.
   split;[lia|]. intros X HX LX EX EL. unfold debit in K. rewrite <-LX in K.
   pose proof (Z.pow_nonneg 4 (Z.of_nat (length X)) ltac:(lia)).
   turn_law (frozen_t1_law_hdN 1 (le_n 1) _ _ _ _ (wake_touch1 p Y ltac:(lia) A _ 0 F) 0).
Qed.
Lemma irregular_run n gd g G W m l r :
 let p:=P0K (S (S n)+2) in let t:=t0 n in
 Nat.even n=false ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n)) (dtsN (S (qE n))) ->
 permit p G -> out_spec p G W m -> needed t<=g -> roomV t g ->
 exists h y, (Z.of_nat g-24*p4 (sizeV t)<=Z.of_nat h<=Z.of_nat g)%Z /\
 (p4 (S (sizeV t))<=Z.of_nat y<=3*p4 (S (sizeV t)))%Z /\
 cfgK K1 [0] W l m ([S0]^^gd *> at_B n g r) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (end_train (sizeV t) h r).
Proof.
 intros p t E D P O F G0.
 destruct (sizes n) as (H & Q & _). fold p t in Q. fold t in H.
 set (I:=(afterE p G-Z.of_nat gd)%Z).
 assert (M:bres I=2).
 { pose proof (gap_mod n E) as A. cbv zeta in A. rewrite <-D in A. unfold bres,I,afterE. lia. }
 pose proof (train_margin n _ _ E P D) as B. rewrite <-p4_eq in B.
 change (Z.of_nat gd+8*p4 (front t-1)<=afterE p G)%Z in B.
 pose proof (four_pos (front t-1)).
 pose proof (full_limit t p G gd W m H Q P O ltac:(lia)) as Limit.
 destruct (front_train t I H M ltac:(unfold I;lia)) as (V & Low & Step).
 destruct O as (Len & Val & Bill). rewrite Q in Len.
 assert (R:Rep (K1,[0],4*t+7,I) W (N.of_nat gd)).
 { split;[intro Z;rewrite Z in Len;cbn in Len;lia|]. split;[exact Len|]. split;[reflexivity|].
   unfold Eh,I. change (hv [0]) with 0%Z. lia. }
 destruct (Step W _ R l m ([S0]^^(g-needed t) *> r)) as (X & U & k & RX & Run & Cost).
 cbn [clS] in Cost. rewrite Nat2N.id in Cost,Run.
 destruct (bounded_down (sizeV t) X V U (g-needed t) k ltac:(unfold sizeV;lia) RX Low G0 ltac:(lia) l r)
   as (y & h & Bounds & Hg & (_ & Paid) & Down).
 exists h,y. split.
 { pose proof (frozen_bound t H) as Fee.
   pose proof (compare_p4 (front t) (sizeV t) ltac:(unfold front,sizeV;lia)).
   unfold frozenLen in Fee. lia. }
 split;[exact Bounds|]. eapply evstep_trans;[|exact Down].
 unfold bare_frozen in Run. rewrite <-zeros_add in Run.
 replace (needed t+0+(g-needed t)) with g in Run by lia. exact Run.
Qed.
End lin3e203_force.

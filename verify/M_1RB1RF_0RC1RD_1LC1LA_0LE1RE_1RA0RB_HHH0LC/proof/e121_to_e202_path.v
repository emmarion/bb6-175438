(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late e112_to_e216_room e115_to_e211_gate
 e126_to_e402_gate e12_to_e12_place e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e201_to_e203_parent e210_to_e690_price
 e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e485_to_e493_digits e50_to_e87_run e51_to_z07_low e56_to_e84_odd
 e63_to_e72_lev e74_to_e96_ind e78_to_e89_e83 e83_to_e105_model e85_to_e121_irr e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi
 r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e121_ind.
Import Znumtheory Zpow_facts lin3r_rules lin3e22_chk lin3e56_memo lin3e72_ind lin3e74_run lin3e23_end lin3e84_seq lin3e72_join lin3e96_ind lin3e112_cls
 lin3e112_join lin3e121_c0 lin3e121_irr lin3e121_lev.
Local Open Scope Z_scope.
Notation costS n a q := (c0cost (lp (seqL (S n))) q (lin3e23_end.x0N (S (S n) + 2)) (Fb0of n a)).
Notation PbS n q := (2 * lp (seqL (S n)) + 5 + q)%nat.
Definition IrrL (n : nat) (a : N) (f : far) : Prop :=
  match f with
  | FarE P q g =>
      cFS n <= Z.of_N a /\ (4 <= q)%nat /\
      Z.of_N (Fb0of n a - 4) + 4 ^ Z.of_nat q + 16 ^ Z.of_nat (lp (seqL (S n))) <= EvEK (lp (seqL (S n))) (lin3e23_end.x0N (S (S n) + 2)) /\
      (4100 <= Fb0of n a)%N /\ ((Fb0of n a - 4) mod 4 <= 2)%N /\
      costS n a q <= Z.of_nat g
  | _ => False
  end.
Notation costL m := (costS m (aEBN m) (S (qE m))).
Theorem eb_IrrL m (a : N) P gg : Nat.even m = false -> a = aEBN m ->
  costL m <= Z.of_nat gg -> IrrL m a (FarE P (S (qE m)) gg).
Proof.
  intros Em -> Hc. destruct (eb_far m Em) as (F1 & F2 & F3 & F4). cbv zeta in F1, F2, F3, F4.
  cbn [IrrL]. split; [exact F3|]. split; [lia|]. split; [exact F4|]. split; [exact F1|]. split; [rewrite F2; lia|exact Hc].
Qed.
Lemma costL_pos m : Nat.even m = false -> 0 < costL m.
Proof.
  intro Em. destruct (eb_far m Em) as (_ & _ & _ & F4). cbv zeta in F4.
  apply c0cost_pos.
  exact (irr_size (S (S m)) (seqL (S m)) ltac:(lia) (memo_seq_closed (S m)) (na_seq (S m)) _ _ F4).
Qed.
End lin3e121_ind.

Module lin3e201_apply.
Import Individual62 lin3e35_kap lin3e84_seq lin3e121_ind lin3e197_dash lin3e72_ind lin3e65_const lin3e112_cls lin3e72_join lin3e69_seq lin3e56_memo
 lin3e200_size lin3e201_law.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition t0 n := lp (seqL (S n)).
Lemma sizes n : 20<=t0 n /\ wide (P0K (S (S n)+2))=4*t0 n+7 /\
 PbS n (S (qE n))=front (t0 n).
Proof.
 destruct (facts n) as (_ & _ & M & Q).
 unfold t0,front,wide. rewrite lp_S in *.
 destruct (memo_seq_closed n) as (_ & H & J & _).
 pose proof (lev_pa (S n) (seqL n) ltac:(lia) H J).
 unfold aL in *. lia.
Qed.
End lin3e201_apply.

Module lin3e216_gap.
Import List Arith NArith ZArith Lia Individual62 ES_v3 lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3r20_round lin3e136_gap lin3r20_jumpc
 lin3e196_short lin3e190_merge lin3e204_marker lin3e204_room lin3e38_lvk lin3e205_arrival lin3e205_pair lin3e208_value lin3e208_gaps
 lin3e197_turn lin3e197_dash lin3e201_apply lin3e203_ret lin3e203_parent lin3e204_end lin3e209_supply lin3e216_room lin3e213_train lin3e213_contact
 lin3e213_pair lin3e20_zone lin3e214_end lin3e93_sweep ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma scale_room n :
 let ka:=S (S n)+2 in let p:=sizeV (t0 n) in let z:=countT ka+sizeM ka in
 10<=p /\ p+4<=z /\ (3*p4 (S p)<=p4 z)%Z.
Proof.
 intros ka p z. destruct (sizes n) as (H & M & _).
 assert (10<=p /\ p+4<=z).
 { unfold p,z,ka,sizeV,countT,tsize,sizeM,PEof,PK. unfold wide in M. lia. }
 split;[lia|]. split;[lia|].
 pose proof (compare_p4 (S (S p)) z ltac:(lia)) as Q.
 rewrite base_scale in Q. pose proof (four_pos (S p)). lia.
Qed.
Lemma next_reserve q p d y t :
 10<=p /\ p<=q<=3*p -> (3*value q d<=5*p4 q)%Z ->
 t+4<=p+q -> (Z.of_nat y<=p4 (p+q))%Z ->
 let z:=p+q in
 (p4 t+16*Z.of_nat (S z)+24 <=nextV z (trainOut q p d) y)%Z.
Proof.
 intros A H L Y z. pose proof (lin3e214_end.upper _ _ _ A H) as T.
 pose proof (compare_p4 (t+4) z ltac:(unfold z;lia)) as C4.
 rewrite lin3e214_end.p4plus in C4. change (p4 4) with 256%Z in C4.
 pose proof (four_pos t).
 pose proof (lin3e38_lvk.p4_lin z ltac:(unfold z;lia)) as M.
 rewrite <-p4_eq in M. unfold nextV,dvValue. fold z in T,Y. lia.
Qed.
End lin3e216_gap.

Module lin3e216_five.
Import lin3e213_pair.
Definition height ka := countT ka+sizeM ka.
End lin3e216_five.

Module lin3e217_train.
Import lin3e116_abs lin3r_rules lin3t_round lin3b1_jump lin3e82_word lin3e15_psi lin3s7_blk lin3e107_cfold lin3e190_merge lin3e38_lvk
 lin3e213_train lin3e35_kap lin3e20_zone lin3e209_supply lin3e213_pair lin3e203_parent lin3e201_apply lin3e216_five lin3e93_sweep.
Local Open Scope nat_scope.
Lemma older_sizes n :
 let q:=S (height (S (S n)+2)) in let p:=sizeV (t0 n) in
 q=2*p+4 /\ p+q=21*t0 n+55 /\ 16*q+24<=gap (p-1).
Proof.
 intros q p.
 destruct (lin3e201_apply.sizes n) as (H & L & _).
 assert (A:q=2*p+4).
 { unfold q,p,height,sizeM,countT,tsize,PEof,PK,sizeV. unfold lin3e197_dash.wide in L. lia. }
 split;[exact A|]. split;[unfold p,sizeV in *;lia|].
 pose proof (gapZ (p-1)) as G. replace (S (p-1)) with p in G by (unfold p,sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin p ltac:(unfold p,sizeV;lia)) as D.
 rewrite <-p4_eq in D. assert (10<=p) by (unfold p,sizeV;lia). lia.
Qed.
End lin3e217_train.

Module lin3e218_limit.
Import lin3e116_abs lin3e82_word lin3e213_train lin3e214_end lin3e216_five lin3e126_foldz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fee z := 4*(mdeZ (Z.of_nat z)+1)+12*Z.of_nat z+24.
Definition credit z V := 32*p4 z-8*(V+2).
Definition bill z := fee z+12*Z.of_nat (S (S z))+16.
(* A first train above one third of its scale leaves at least four
   full scales of credit after the second train. *)
Lemma gain t z V g :
 p4 z<=3*V ->
 4*p4 (t+S z)<=credit (t+S z) (trv t (nextV z V g)).
Proof.
 intro H. set (I:=nextV z V g).
 assert (A:2*(I+2)<=7*p4 (S z)).
 { unfold I,nextV,dvValue. rewrite fourS. pose proof (four_pos z). lia. }
 pose proof (four_pos t).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 t) ltac:(lia) A).
 pose proof (trv_formula t I).
 unfold credit. rewrite p4plus. nia.
Qed.
Lemma select0 z V :
 bres V=2%nat -> 2<=V -> bill z<=credit z V ->
 let k:=Z.to_nat (fee z) in
 Z.of_nat k=fee z /\
 vendV (KE,[0%nat],z,V) (N.of_nat k) =
 Some (KE,[],S (S z),credit z V-Z.of_nat k).
Proof.
 intros R H P k. assert (F:0<=fee z) by (unfold fee,mdeZ;nia).
 assert (E:Z.of_nat k=fee z) by (unfold k;lia).
 split;[exact E|].
 unfold vendV,lval. rewrite R,nat_N_Z. change (hv [0%nat]) with 0.
 unfold bill,credit in P. unfold fee in P,E.
 change (Z.of_nat 0) with 0. change (Z.of_nat 2) with 2.
 destruct (bres_spec V) as (u & D & B).
 repeat match goal with |- context[(?a <=? ?b)%Z] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end.
 cbn [andb]. unfold credit. f_equal. f_equal. ring.
Qed.
End lin3e218_limit.

Module lin3e218_space.
Import lin3e136_gap lin3e213_train lin3e203_ret lin3e203_parent lin3e201_law lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition ample z g := (1024*p4 z<=Z.of_nat g)%Z.
Definition slack z h := (256*p4 z<=Z.of_nat h)%Z.
End lin3e218_space.

Module lin3e218_zero.
Import lin3t_round lin3e190_merge lin3e218_limit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition width0 z := S (S z).
Definition free0 z V h :=
 Z.to_nat (Z.of_nat h+lin3e213_contact.base (width0 z)-credit z V).
Definition count0 z V b :=
 Z.to_nat (Z.of_nat b+10+credit z V+bias (width0 z)).
End lin3e218_zero.

Module lin3e218_return.
Import lin3e116_abs lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e190_merge lin3e213_contact lin3e213_train lin3e212_merge lin3e213_pair
 lin3e212_edge lin3e115_entry lin3e83_law lin3e216_gap lin3e203_parent lin3e201_apply lin3e216_five lin3e217_train lin3e218_space lin3e218_limit
 lin3e218_zero lin3e107_cfold lin3e38_lvk lin3e126_foldz lin3e9_inv lin3m2_ahalf lin3w_wipe lin3e93_sweep lin3e214_end lin3e214_five lin3c3_marker lin3e203_ret.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition residue0 z V h := free0 z V h - cOv (width0 z).
Definition frozen0 z g r := WOv (width0 z) *> [S0]^^g *> r.
Definition returned0 z V b l X h r :=
 walkS l [X] (N.of_nat (5+count0 z V b))
     (frozen0 z (residue0 z V h) r).
Definition return_bounds z V b h :=
 (0<=V /\ Z.of_nat h-40*p4 z<=Z.of_nat (residue0 z V h)<=Z.of_nat h /\
    3*p4 z<=Z.of_nat (count0 z V b))%Z.
Theorem clear_dv z V b l X h r last :
 10<=z -> (4*p4 z<=credit z V)%Z -> slack z h ->
 trainEnd [0] z V b (ls l (btoks [X])) (endpart h r) last ->
 return_bounds z V b h /\ last -[tm]->+ returned0 z V b l X h r.
Proof.
 intros Z0 Bound A (R & U & W & t & n & RX & M & ->).
 assert (C:(bill z<=credit z V)%Z).
 { pose proof (scale_square z Z0). unfold bill,fee,mdeZ. rewrite !Nat2Z.inj_succ. nia. }
 assert (Y:(2<=V)%Z) by (pose proof (four_pos 0);lia).
 destruct (select0 z V R Y C) as (J & T).
 set (k:=Z.to_nat (fee z)) in *. set (q:=width0 z).
 assert (Cost:(12*Z.of_nat q<=credit z V-Z.of_nat k)%Z)
   by (unfold bill in C;unfold q,width0;lia).
 pose proof (lin3e38_lvk.p4_lin z ltac:(lia)) as P. rewrite <-p4_eq in P.
 pose proof (base_range q). pose proof (proj1 (cOv_spec q)). unfold slack in A.
 assert (G:k<=h /\ (Z.of_nat h-40*p4 z<=Z.of_nat h+lin3e213_contact.base q-credit z V-Z.of_nat (cOv q))%Z)
   by (unfold credit,q,width0 in *;lia).
 split.
 { unfold return_bounds,residue0,free0,count0,bias. unfold q,width0 in *. lia. }
 destruct (vendVC_ok _ _ _ T _ _ RX (ls l (btoks [X])) n ([S0]^^(h-k) *> r))
  as (Yw & i & m & D & Run & Q).
 rewrite Nat2N.id in Run,Q. cbn [clS] in M,Q.
 destruct (empty_return q _ _ _ (h-k) ltac:(unfold q,width0;lia) D ltac:(lia) ltac:(lia)
   l (btoks [X]) m r) as (a & Eq & Done).
 unfold endpart. replace h with (k+(h-k)) at 1 by lia. rewrite zeros_add.
 eapply evstep_progress_trans;[exact Run|].
 unfold returned0,frozen0. rewrite (walkS_chr _ _ _ _ (3+count0 z V b)) by (rewrite Nat2N.id;lia).
 replace (count0 z V b) with a by (unfold count0;fold q;lia).
 unfold residue0,free0. fold q.
 replace (Z.to_nat (Z.of_nat h+lin3e213_contact.base q-credit z V)-cOv q)
   with (Z.to_nat (Z.of_nat (h-k)+lin3e213_contact.base q-(credit z V-Z.of_nat k)-Z.of_nat (cOv q))) by lia.
 exact Done.
Qed.
Definition depth n := sizeV (t0 n)+S (height (S (S n)+2)).
Definition pairValue n d g :=
 let ka:=S (S n)+2 in
 trv (sizeV (t0 n)) (nextV (height ka) (trainOut (sizeM ka) (countT ka) d) g).
Definition pairMass n B g :=
 let ka:=S (S n)+2 in massO (countT ka) B g+trainMass (sizeV (t0 n)).
(* The Dv crossing already leaves a head-zero register with reading
   nextV. Keep it intact and read the second train directly. *)
Theorem return_pair n d B g l X h r last :
 let ka:=S (S n)+2 in let t:=sizeV (t0 n) in
 let q:=sizeM ka in let p:=countT ka in let V:=pairValue n d g in
 (p4 q+2*p4 p<=3*value q d<=5*p4 q)%Z -> (p4 p<=Z.of_nat g<=p4 (height ka))%Z ->
 slack (depth n) h ->
 tailState q p d B (ls l (btoks [X])) (endpart g (mk6 *> end_train t h r)) last ->
 return_bounds (depth n) V (pairMass n B g) h /\
 last -[tm]->+ returned0 (depth n) V (pairMass n B g) l X h r.
Proof.
 intros ka t q p V (Lo & Hi) (Low & Top) A Tail.
 pose proof (train_sizes ka ltac:(unfold ka;lia)) as Scale. fold p q in Scale.
 destruct (older_sizes n) as (Q & _ & Space). fold t ka in Q,Space.
 destruct (scale_room n) as (T & Gap & _). fold t ka in T,Gap.
 assert (Floor:(p4 (p+q)<=3*trainOut q p d)%Z).
 { clear - Lo. pose proof (trv_formula p (value q d)).
   pose proof (four_pos p). unfold trainOut. rewrite p4plus. nia. }
 pose proof (gain t (p+q) _ g Floor) as Credit.
 destruct (cross_dv q p d B _ g _ last Scale Hi ltac:(pose proof (price _ _ Scale);lia) Tail)
   as (mid & Step & Held).
 rewrite split_train in Held by lia.
 destruct (through_KE [0] (S (height ka)) t _ (massO p B g) _ _ mid
   (next_reserve _ _ _ _ _ Scale Hi Gap Top) Space Held) as (out & Run & Second).
 destruct (clear_dv (depth n) V (pairMass n B g) l X h r out ltac:(unfold depth;lia) Credit A Second)
   as (Bound & Finish).
 split;[exact Bound|]. eapply evstep_progress_trans;[exact Step|].
 exact (evstep_progress_trans _ _ _ _ Run Finish).
Qed.
End lin3e218_return.

Module lin3e219_path.
Import lin3e201_apply lin3e217_train lin3e218_return.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma depth_formula n : depth n=21*t0 n+55.
Proof. exact (proj1 (proj2 (older_sizes n))). Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
End lin3e219_path.

Module lin3e219_cost.
Import lin3t_round lin3b1_jump lin3r20_round lin3e190_merge lin3e38_lvk lin3e35_kap lin3e212_short lin3e203_parent lin3e201_apply lin3e9_unit lin3e218_limit
 lin3e218_zero lin3e218_return lin3e89_climb lin3e89_tokj lin3e83_law lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma kr_max ka : (3<=ka)%nat -> KR (PK ka)<=32*p4 (PK ka).
Proof.
 intro H. rewrite (KR_val _ H). unfold KRv. rewrite p2_pow,p4_eq.
 replace (4*pK ka+9) with (2*Z.of_nat (PK ka)+5) by (unfold PK,pK;lia).
 rewrite Z.pow_add_r, Z.pow_mul_r by lia.
 change (2^2) with 4. change (2^5) with 32. unfold pK. lia.
Qed.
End lin3e219_cost.

Module lin3e221_place.
Import lin3e17_val lin3e35_cst lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone
 lin3e212_merge lin3e212_short lin3e36_resK lin3e213_pair lin3e115_entry lin3e203_parent lin3e216_five lin3e216_room lin3e218_return lin3e92_crossz
 lin3e83_law lin3e219_cost lin3e12_place lin3s3_ret lin3e37_lean lin3e92_inv lin3e89_climb lin3e35_size lin3e9_unit lin3e9_inv lin3e220_merge
 lin3e220_choice lin3e221_blocks lin3e448_cross lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fixedCost ka :=
 KR (PK ka)+(8*Z.of_N (LpN (PK ka))-3*Z.of_nat (PK ka)-4).
Definition expense ka i t := fixedCost ka-4*remT ka i (2+t).
Definition gapAfter ka i t m := Z.to_nat (Z.of_nat m-1-expense ka i t).
Definition sufficient ka m :=
 4096<=Z.of_nat m /\ fixedCost ka+4101<=Z.of_nat m.
Lemma carry_funds ka i j :
 (3<=ka)%nat -> 0<=remT ka i j -> sufficient ka (countM ka i j).
Proof.
 intros K T. pose proof (OG_R (PK ka) (lin3e38_lvl.regPL ka 0 K)) as L. pose proof (KR_K ka K) as R.
 pose proof (lin3e35_hcr.pow4_L (PK ka)) as Q. rewrite Nat2Z.inj_succ,Z.pow_succ_r in Q by lia.
 assert (B:1000*4^Z.of_nat (PK ka)+4100<=OGK ka).
 { pose proof (PZ ka K). pose proof (lZ ka K). pose proof (lin3e38_lvk.p4_lin (PK ka) ltac:(unfold PK;lia)).
   assert (C:100<=4^Z.of_nat (PK ka)) by (unfold PK in *;lia). clear - L C. nia. }
 unfold sufficient,countM,gainM,fixedCost. lia.
Qed.
Lemma funds_above ka z m :
 (3<=ka)%nat -> (6<=z)%nat -> (S (S (S (PK ka)))<=z)%nat ->
 3*p4 z<=Z.of_nat m -> sufficient ka m.
Proof.
 intros K V J M. pose proof (kr_max ka K).
 pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 rewrite <-p4_eq,fourS in U.
 pose proof (compare_p4 _ _ J) as C. rewrite !fourS in C.
 pose proof (compare_p4 _ _ V) as T. change (p4 6) with 4096 in T.
 unfold sufficient,fixedCost. lia.
Qed.
Lemma train_funds n m :
 let ka:=(S (S n)+2)%nat in
 3*p4 (depth n)<=Z.of_nat m -> sufficient ka m.
Proof.
 intros ka M. refine (funds_above ka (depth n) m _ _ _ M).
 - unfold ka. lia.
 - unfold depth,sizeV. lia.
 - unfold ka,depth,height,sizeM,PEof. lia.
Qed.
Lemma can_place ka i t m :
 sufficient ka m -> 0<=remT ka i (2+t) ->
 let w:=gapAfter ka i t m in
 (4100<=w)%nat /\ Z.of_nat m-1=expense ka i t+Z.of_nat w.
Proof. unfold sufficient,gapAfter,expense. intros. cbv zeta. lia. Qed.
Local Open Scope nat_scope.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3b1_jump.LpN lin3e93_sweep.p4.
(* At a landing, adding one token costs the same amount whether
   the incoming gap was the end of a walk or a fresh token. *)
Lemma place_reading ka i t l G r w :
 3<=ka -> expOK i (2+t) -> (4096<=G)%N -> arrival_data ka i t ->
 (3*Z.of_nat w=3*Z.of_N G+20-4*tokJ ka i (2+t))%Z ->
 arrival ka i t l G r -[tm]->+
 walkS l (blocks ka i (S t)) (N.of_nat (6*Lp (PK ka)+2)) (trainS (PK ka) (N.of_nat w) r).
Proof.
 intros K I B (_ & S1 & U & D) V.
 pose proof (tok_div3 ka K i (2+t) ltac:(lia) I) as T.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 pose proof (KR_K ka K) as E. fold p in E.
 assert (Pl:placeB p s (G-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[exact K|exact S1|]. fold p. clear - V E T D B. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (blocks ka i t))) r ltac:(unfold p,PK;lia) Pl) as Q.
 rewrite dts_train in Q by (unfold p,PK;lia).
 rewrite more_block. unfold walkS,trainS. fold p. rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
   by (clear - T U;lia). exact Q.
Qed.
Lemma return_price ka i t m w : 3<=ka -> expOK i (2+t) ->
 (Z.of_nat m-1=expense ka i t+Z.of_nat w)%Z ->
 (3*Z.of_nat w=3*Z.of_N (N.of_nat (m+3))+20-4*tokJ ka i (2+t))%Z.
Proof.
 intros K I V. pose proof (KR_K ka K). pose proof (tok_div3 ka K i (2+t) ltac:(lia) I).
 unfold expense,fixedCost in V. lia.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3b1_jump.LpN lin3e93_sweep.p4.
End lin3e221_place.

Module lin3e221_full.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e213_contact lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e212_merge
 lin3e212_short lin3e36_resK lin3e213_pair lin3e115_entry lin3e216_room lin3e214_ceiling lin3e104_cst lin3e92_inv lin3e35_size lin3e220_merge
 lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e221_blocks lin3e221_place lin3e448_cross lin3e35_wok lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition mergeOK ka i t :=
 enables ka i t /\ bandR ka i (2+t)=true.
Definition overOK ka i t w :=
 (signedM ka i (2+t) w+Z.of_nat (cOv (sizeM ka))<=0)%Z.
Definition frozenM ka i t w r :=
 WOv (sizeM ka) *> [S0]^^(residueM ka i (2+t) w) *> r.
Lemma ample_guard ka i t w z :
 3<=ka -> bandR ka i (2+t)=true -> S (sizeM ka)<=z ->
 (2*p4 z<=Z.of_nat w)%Z ->
 overOK ka i t w /\ (p4 z<=Z.of_nat (residueM ka i (2+t) w))%Z.
Proof.
 intros K H Q W. unfold bandR in H. apply Z.leb_le in H.
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (ceiling (PK ka) (szPL ka 0 K) (remT ka i (2+t))
   ltac:(unfold PK;(clear - H0 H1;lia)) ltac:(clear - H;lia)) as M.
 change (2*billM ka i (2+t)<3*4^Z.of_nat (sizeM ka))%Z in M.
 rewrite <-p4_eq in M.
 pose proof (compare_p4 _ _ Q) as Y. rewrite fourS in Y.
 assert (N:5<=sizeM ka) by (unfold sizeM,PEof,PK;lia). pose proof (lin3e38_lvk.p4_lin _ N) as U.
 rewrite <-p4_eq in U. pose proof (proj1 (cOv_spec (sizeM ka))).
 unfold overOK,residueM,remain,signedM. lia.
Qed.
End lin3e221_full.

Module lin3e202_path.
Import Individual62 lin3e201_law lin3e201_apply.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition at_B n g r :=
 lin3e51_wakef.fzB (front (t0 n)) ([S1] *> [S0]^^g *> r).
End lin3e202_path.

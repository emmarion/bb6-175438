(* lin3yb1_paid (stage lin3yb1): lin3xv6_kind.next_paid for a row of ANY mass W (the line's rows have mass massR / 16336): an unpaid row whose price has passed an eighth of its top
   pays its toll one date later, with two markers to spare.  The proof is lin3xv6_kind's with massR k j replaced by W. *)
From L3 Require lin3exv_dates lin3e227_upper lin3e570_row lin3e584_row lin3e647_price lin3e586_gain lin3e671_law lin3e668_law lin3e663_drift lin3e772_index lin3i23_rows lin3i43_cut lin3xi2_gone lin3exv_dates lin3xu0_row lin3xu0_walk lin3xu0_state lin3xe2_row lin3e565_tail.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e547_product lin3e555_order lin3e570_row lin3e573_order lin3e659_bound lin3e9_unit lin3w11_mass lin3w11_rows lin3exv_law lin3exv_rows lin3exv_edge.
Import ListNotations.
From L3 Require Import lin3xu0_state.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT kapT tollL lin3e671_law.rootDate AP.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Theorem next_paidW k j d r W u : 7<=k -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT k (S j) -> dP d=PL k (S (S j)) -> vL (lamT (S j)) (kapT k (S j)) r=W -> (0<W)%Z -> 5<=u -> (4^Z.of_nat (dP d)<=8*rowPrice d r u)%Z ->
 (tollL (dP d)<=rowPrice d r (S u))%Z /\ wideMarker d r (S u)+2<=S u/2 /\ exists jT,jT+1<=S u/2 /\ (tollL (dP d)<=valueAt d r (S u) jT)%Z.
Proof.
 intros K D El Ek Ep Em0 Mp U V. pose proof (Nat.div_mod u 2 ltac:(lia)) as E. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as Ub. set (i:=u/2) in *.
 assert (I:2<=i) by lia. set (h:=S u/2).
 assert (Hh:(u mod 2=0 /\ h=i) \/ (u mod 2=1 /\ h=S i)).
 { destruct (u mod 2) as [|[|w]];[left|right|lia];split;try reflexivity;unfold h;symmetry;[apply (Nat.div_unique (S u) 2 i 1)|apply (Nat.div_unique (S u) 2 (S i) 0)];lia. }
 change (rowPrice d r u) with (valueAt d r u (u/2)) in V. fold i in V.
 assert (Eu:((lamT (S j)-1)*valueAt d r u i+kapT k (S j)=gainAt (lamT (S j)) u i*W)%Z) by (pose proof (lin3i43_cut.mass_at d r u i D ltac:(lia)) as V0;rewrite El,Ek,Em0 in V0;exact V0). pose proof (proj1 (kap_small k (S j) K)) as Kp. pose proof (lam_big (S j)) as L. change (2^20)%Z with 1048576%Z in L.
 assert (Em:vL (dlam d) (dkap d) r=W) by (rewrite El,Ek;exact Em0). rewrite Ep in V|-*.
 set (l:=lamT (S j)) in *. set (g:=(muL l^Z.of_nat (i-2)*l^Z.of_nat (i-2))%Z).
 assert (m0:(l<=muL l<=4*l)%Z) by (unfold muL;lia).
 assert (g0:(0<=g)%Z) by (unfold g;apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia).
 assert (T:(tollL (PL k (S (S j)))<=valueAt d r (S u) (h-2))%Z).
 { rewrite <-Ep. apply (lin3i43_cut.toll_at d r (S u) (h-2) W D);[rewrite Ep;exact (regPL k _ ltac:(lia))|rewrite El;exact (lamT_ge _)|rewrite El,Ek,Ep;exact (lin3i23_rows.all_constant k (S j) ltac:(lia))|lia|exact Em|].
   rewrite El,Ep. fold l. assert (X0:(0<4^Z.of_nat (PL k (S (S j))))%Z) by (apply Z.pow_pos_nonneg;lia).
   destruct Hh as [(M & H)|(M & H)];rewrite H.
   - assert (G:(gainAt l u i=muL l^2*(l^2*g))%Z) by (unfold gainAt,g;replace (u-i) with i by lia;replace (Z.of_nat i) with (2+Z.of_nat (i-2))%Z by lia;rewrite !Z.pow_add_r by lia;ring).
     assert (G2:(gainAt l (S u) (i-2)=l^5*g)%Z) by (unfold gainAt,g;replace (Z.of_nat (S u-(i-2))) with (5+Z.of_nat (i-2))%Z by lia;rewrite !Z.pow_add_r by lia;ring).
     rewrite G in Eu. rewrite G2. clear G G2. clearbody g. clear - Eu V L Kp Mp X0 g0 m0. revert Eu V L Kp Mp X0 g0 m0. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j))))%Z l (kapT k (S j)) W (muL l). clear. intros x X l kp N mu Eu V L Kp Mp X0 g0 m0.
     assert (W0:(0<=l*l*(g*N))%Z) by (apply Z.mul_nonneg_nonneg;[nia|apply Z.mul_nonneg_nonneg;lia]).
     assert (Mu:(mu*mu<=16*(l*l))%Z) by nia.
     assert (W:((l-1)*X<=8*(16*(l*l)*(l*l*(g*N))))%Z).
     { apply Z.le_trans with (8*(mu*mu*(l*l*(g*N))))%Z.
       - replace (mu*mu*(l*l*(g*N)))%Z with (mu^2*(l^2*g)*N)%Z by ring. rewrite <-Eu. assert ((l-1)*X<=(l-1)*(8*x))%Z by (apply Z.mul_le_mono_nonneg_l;lia). lia.
       - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_r;assumption. }
     replace (l^5*g*N)%Z with (l*(l*l*(l*l*(g*N))))%Z by ring. replace (16*(l*X))%Z with (l*(16*X))%Z by ring. apply Z.mul_le_mono_nonneg_l;[lia|].
     assert (4096*X<=(l-1)*X)%Z by (apply Z.mul_le_mono_nonneg_r;lia). lia.
   - assert (G:(gainAt l u i=muL l^2*(l^3*g))%Z) by (unfold gainAt,g;replace (Z.of_nat (u-i)) with (3+Z.of_nat (i-2))%Z by lia;replace (Z.of_nat i) with (2+Z.of_nat (i-2))%Z by lia;rewrite !Z.pow_add_r by lia;ring).
     assert (G2:(gainAt l (S u) (S i-2)=muL l*(l^5*g))%Z) by (unfold gainAt,g;replace (Z.of_nat (S u-(S i-2))) with (5+Z.of_nat (i-2))%Z by lia;replace (Z.of_nat (S i-2)) with (1+Z.of_nat (i-2))%Z by lia;rewrite !Z.pow_add_r by lia;ring).
     rewrite G in Eu. rewrite G2. clear G G2. clearbody g. clear - Eu V L Kp Mp X0 g0 m0. revert Eu V L Kp Mp X0 g0 m0. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j))))%Z l (kapT k (S j)) W (muL l). clear. intros x X l kp N mu Eu V L Kp Mp X0 g0 m0.
     assert (W0:(0<=mu*(l*l*l*(g*N)))%Z) by (apply Z.mul_nonneg_nonneg;[lia|];apply Z.mul_nonneg_nonneg;[nia|apply Z.mul_nonneg_nonneg;lia]).
     assert (W:((l-1)*X<=8*(4*l*(mu*(l*l*l*(g*N)))))%Z).
     { apply Z.le_trans with (8*(mu*(mu*(l*l*l*(g*N)))))%Z.
       - replace (mu*(mu*(l*l*l*(g*N))))%Z with (mu^2*(l^3*g)*N)%Z by ring. rewrite <-Eu. assert ((l-1)*X<=(l-1)*(8*x))%Z by (apply Z.mul_le_mono_nonneg_l;lia). lia.
       - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_r;[exact W0|lia]. }
     replace (mu*(l^5*g)*N)%Z with (l*(l*(mu*(l*l*l*(g*N)))))%Z by ring. replace (16*(l*X))%Z with (l*(16*X))%Z by ring. apply Z.mul_le_mono_nonneg_l;[lia|].
     assert (4096*X<=(l-1)*X)%Z by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 assert (Hu:h<=S u) by (unfold h;apply Nat.Div0.div_le_upper_bound;lia).
 split;[|split].
 - change (rowPrice d r (S u)) with (valueAt d r (S u) h). rewrite <-Ep. refine (Z.le_trans _ _ _ (eq_ind_r (fun p=>_ p<=_)%Z T Ep) _). apply mark_order;try lia;[exact D|]. unfold capital. rewrite Em. lia.
 - fold h. pose proof (lin3exv_dates.toll_ratio' k j K) as TR.
   destruct (lin3e663_drift.reached_bar d r (S u) (h-2) ltac:(fold h;lia) ltac:(rewrite Ep;lia)) as [_ B]. lia.
 - exists (h-2). split;[fold h;lia|exact T].
Qed.

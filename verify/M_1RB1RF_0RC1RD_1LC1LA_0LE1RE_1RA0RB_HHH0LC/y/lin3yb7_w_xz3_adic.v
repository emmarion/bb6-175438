(* lin3yb7_w_xz3_adic, by hand (stage lin3xz3): EVERY ROW THAT IS FAR ENOUGH FROM ITS START HAS A PRICE IN lin3xz3_num.adicAt.  The row is an argument: a deck d with the size, factor and shift of row j of level k, any start r, any date u.
   floorR k j = 8 (k + j) + 72;   row_adicAt2 : k + j + 10 <= 2^(j+1) (u - u/2) is enough; it is lin3yb7_w_xz0_cell.row_adic with the floor and the size facts.   No level cap, no width. *)
From Coq Require Import Arith ZArith Lia Znumtheory.
From L3 Require lin3xz3_num lin3yb7_w_xz0_cell lin3xy4_adic lin3xw8b_num lin3e714_train lin3xx3_fit lin3e39_inst lin3e38_lvl lin3e35_kap lin3e83_law lin3e570_row lin3e573_order lin3e93_sweep lin3xx0_root lin3e774_residue.
From L3 Require Import lin3e41_tow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation scale := lin3e774_residue.scale.
Definition floorR (k j:nat) : nat := (8*(k+j)+72)%nat.
Lemma grow4 q : 50*(Z.of_nat q+7)<=4^(Z.of_nat q+7).
Proof. induction q as [|q IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat q)+7) with (Z.succ (Z.of_nat q+7)) by lia. rewrite Z.pow_succ_r by lia. lia. Qed.
Lemma div_join D y c W w : (D | y-c) -> (D | 3*c+W) -> W=3*w -> (D | 3*y+3*w).
Proof. intros A B E. replace (3*y+3*w) with (3*(y-c)+(3*c+W)) by (rewrite E;ring). apply Z.divide_add_r;[apply Z.divide_mul_r;exact A|exact B]. Qed.
Section Row.
Variables (k j:nat).
Hypothesis K : (7<=k)%nat.
Hypothesis J : (j+4<=k)%nat.
Local Notation P := (lin3e38_lvl.PL k (S (S j))).
Local Notation s := (Z.of_nat k+Z.of_nat j).
Lemma four_k : 50*Z.of_nat k<=4^Z.of_nat k.
Proof. pose proof (grow4 (k-7)) as G. replace (Z.of_nat (k-7)+7) with (Z.of_nat k) in G by lia. exact G. Qed.
Lemma size_low : 1000*Z.of_nat k<=Z.of_nat P.
Proof.
 pose proof (lin3xy4_adic.size_at k (S (S j)) ltac:(lia)) as E. pose proof four_k as G. replace (Z.of_nat (S (S j))) with (2+Z.of_nat j) in E by lia. rewrite Z.pow_add_r in E by lia. change (4^2) with 16 in E.
 assert (T:1<=4^Z.of_nat j) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat j) ltac:(lia) ltac:(lia));lia).
 assert (1*(46*4^Z.of_nat k-8)<=4^Z.of_nat j*(46*4^Z.of_nat k-8)) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Lemma floor_pow : scale (floorR k j)=2^80*2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)).
Proof.
 clear. unfold lin3e774_residue.scale,floorR. rewrite lin3xx0_root.pow4_two by lia. symmetry. etransitivity;[symmetry;apply Z.pow_add_r;lia|]. apply (f_equal (Z.pow 2)). lia.
Qed.
Lemma pow_floor : 1000*scale (floorR k j)<=2^(16*(s+10)).
Proof.
 clear. unfold lin3e774_residue.scale,floorR. rewrite lin3xx0_root.pow4_two by lia. set (e:=2*Z.of_nat (8*(k+j)+72)). assert (E:16*(s+10)=16+e) by (unfold e;lia). assert (E0:0<=e) by (unfold e;lia). rewrite E. clearbody e. clear E.
 rewrite Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) E0) as Q. change (2^16) with 65536. generalize dependent (2^e). intros q Q. lia.
Qed.
Lemma floors : lin3xx3_fit.floorOK P (floorR k j) /\ Z.of_nat P*Z.of_nat P<=scale (floorR k j).
Proof.
 pose proof size_low as Lo. pose proof (lin3xy4_adic.size_top k (S (S j)) ltac:(lia)) as Tp. set (p:=Z.of_nat P) in *.
 assert (P0:1000<=p) by lia.
 assert (Lm:Z.of_nat (lin3e714_train.limit P)=(4*p+16)^2) by (unfold lin3e714_train.limit,p;rewrite Nat2Z.inj_pow;lia).
 assert (Pp:1000*p<=p*p) by (apply Z.mul_le_mono_nonneg_r;lia). assert (S1:(4*p+16)^2+2<=17*p^2) by lia.
 assert (S2:((4*p+16)^2+2)^4<=(17*p^2)^4) by (apply Z.pow_le_mono_l;split;[pose proof (Z.pow_nonneg (4*p+16) 2 ltac:(lia));lia|exact S1]).
 assert (E8:(17*p^2)^4=83521*p^8) by ring.
 assert (U8:p*p<=p^8) by (replace (p^8) with (p*p*p^6) by ring;assert (1<=p^6) by (change 1 with (1^6);apply Z.pow_le_mono_l;lia);rewrite <-(Z.mul_1_r (p*p)) at 1;apply Z.mul_le_mono_nonneg_l;lia).
 assert (P8:p^8<=2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4))).
 { clear - Tp P0. set (e:=2*(Z.of_nat k+Z.of_nat (S (S j)))+4) in *. assert (E0:0<=e) by (unfold e;lia). clearbody e. rewrite (Z.mul_comm 8),(Z.pow_mul_r 2 e 8 E0 ltac:(discriminate)). apply Z.pow_le_mono_l. split;[clear - P0;lia|exact Tp]. }
 pose proof floor_pow as Tw.
 set (e3:=2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4))) in *. rewrite E8 in S2. set (e2:=p^8) in *. set (e1:=((4*p+16)^2+2)^4) in *. change (2^80) with 1208925819614629174706176 in Tw.
 assert (T1:lin3xw8b_num.thinF P<=scale (floorR k j)).
 { unfold lin3xw8b_num.thinF. rewrite Lm,Tw. fold e1. clearbody e1 e2 e3 p. clear - S2 P8 U8 P0 Pp. lia. }
 assert (T2:p*p<=scale (floorR k j)).
 { rewrite Tw. clearbody e1 e2 e3. clear - U8 P8 P0 Pp. lia. }
 split;[|exact T2]. clear - Lo T1 K J. unfold p in Lo. unfold lin3xx3_fit.floorOK. rewrite lin3e93_sweep.p4_eq.
 split;[clear T1;lia|]. split;[clear -K;unfold floorR;lia|]. split;[clear T1;apply Nat.div_le_lower_bound;unfold floorR;lia|exact T1].
Qed.
Variables (d:ldat) (r:Z) (u:nat).
Hypothesis Ld : LvD d.
Hypothesis El : dlam d=lin3e39_inst.lamT (S j).
Hypothesis Ek : dkap d=lin3e39_inst.kapT k (S j).
Hypothesis Ep : dP d=P.
Theorem row_adicAt2 : (Z.of_nat (k+j+10)<=2^Z.of_nat (S j)*Z.of_nat (u-u/2)) -> lin3xz3_num.adicAt (dP d) (floorR k j) (lin3e570_row.rowPrice d r u).
Proof.
 intro Far. destruct floors as (Fo & Sq). rewrite Ep. split;[exact Fo|]. pose proof (lin3xy4_adic.wd_cone k K (S j)) as Co. cbv zeta in Co. destruct Co as ((w & W0 & Ew) & W1 & W2 & P0).
 pose proof four_k as G4. pose proof size_low as Lo.
 pose proof (lin3xy4_adic.size_at k 0 ltac:(lia)) as Pu. change (4^Z.of_nat 0) with 1 in Pu. change (lin3e38_lvl.PL k 0) with (lin3e35_kap.PK k) in Pu.
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=2*lin3e83_law.pK k+2) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 set (a:=s+10). assert (R:16*a<=lin3e83_law.pK k) by (unfold a;lia).
 pose proof (lin3xy4_adic.wd_fix k (16*a) K ltac:(unfold a;lia) ltac:(lia) (S j)) as Fx.
 assert (Hu:(u/2<=u)%nat) by (apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (lin3yb7_w_xz0_cell.row_adic k j d r u (u/2) a (16*a) K Ld El Ek Hu ltac:(unfold a;lia) R ltac:(rewrite <-Z.mul_assoc;unfold a;lia)) as Av.
 change (lin3e573_order.valueAt d r u (u/2)) with (lin3e570_row.rowPrice d r u) in Av.
 exists (16*a),w. split;[unfold a;lia|]. split.
 { apply (div_join _ _ _ _ _ Av Fx Ew). }
 split;[rewrite <-Ew;split;[exact W1|exact W2]|]. split;[|exact Sq]. unfold a. exact pow_floor.
Qed.
End Row.

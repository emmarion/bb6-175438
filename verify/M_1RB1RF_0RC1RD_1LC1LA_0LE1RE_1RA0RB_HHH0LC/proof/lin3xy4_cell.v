From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int e122_to_i44_rear
 e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e35_to_e702_origin
 e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e516_to_e581_gate e556_to_i44_tape
 e573_to_e601_four e623_to_w03_size e702_to_xd9_head e724_to_xv5_poly e726_to_xu2_inst e764_to_ya6_gone e768_to_ya5_kstop e772_bounds_to_bounds
 e774_to_e775_base e774_to_xu9_res e83_to_e105_model e84_to_e734_frozen e9_to_e16_pi ex4_to_xp0_read exi_to_xx3_fit f10_to_f10_stage f80_to_xv9_deep
 h17_to_x17_mark h95_to_xx3_read xe2_to_xy4_adic xw4_to_xw4_even xw8_to_xx5_room xy4_to_xz6_num.
From BusyCoq Require BB62 TM.
From L3 Require lin3e15_ucls lin3xw8b_read lin3b1_jump lin3e105_skel lin3e35_kap lin3xx0_root lin3xw4_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e93_sweep.
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e725_tag lin3f10_guard lin3f27_link lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Local Notation AP := lin3e9_unit.AP.
(* The collision cell above the root: date 0 mod 4, 399.9 X < 15 A <= 472 X.
     The two frozen words are read together by lin3xw8b_read.read_pairB, either directly or on the ladder.
     thin_none : even at the root (i = j = 0), the rest of the fee is outside the thin set lin3xw8b_num.thin7, by the 2-adic value of the row's prices (lin3xy4_adic, lin3xy4_rest);
     read_pair : the next register reads the slot, exit FV, at the root or above it. read_even specializes this to an even row.   The row: lin3zg_free.cell_slot. *)
Definition stripRow (d:ldat) (y:Z) (x:nat) : Prop := let P:=dP d in x mod 2=0 /\ (y<=AP P)%Z /\ (lin3xu2_core.onStrip P 0 y /\ x mod 4=0) /\ 2<=dh d /\ dh d+0<P /\ 0<=P/2 /\ lin3xu2_seed.windowed P (dh d) y.
Lemma rest_div D xx y b c p cc w : (D | xx)%Z -> (D | b-cc)%Z -> (D | c-cc)%Z -> (D | 3*cc+w)%Z -> (D | 3*(1024*(xx*xx)-128*xx*(y-b)-32*xx+b+4*c+9*p+14)+(5*w-27*p-42))%Z.
Proof.
 intros Vx Db Dc Fx. replace (3*(1024*(xx*xx)-128*xx*(y-b)-32*xx+b+4*c+9*p+14)+(5*w-27*p-42))%Z with (xx*(3*(1024*xx-128*(y-b)-32))+3*(b-cc)+12*(c-cc)+5*(3*cc+w))%Z by ring.
 apply Z.divide_add_r;[apply Z.divide_add_r;[apply Z.divide_add_r|]|];[apply Z.divide_mul_l;exact Vx|apply Z.divide_mul_r;exact Db|apply Z.divide_mul_r;exact Dc|apply Z.divide_mul_r;exact Fx].
Qed.
(* The fee rest uses the same exponent as the price on the strip. *)
Lemma need_at P : lin3e42_fast.RegA P -> lin3xw8_pick.needR P=(8*Z.of_N (lin3b1_jump.LpN (2*P+2))-6*Z.of_nat P-4)%Z.
Proof.
 intros (Rg & Ch & _).
 pose proof (lin3xu3_num.need_form P Rg Ch) as N. pose proof (lin3e35_hcr.pow4_L (2*P+2)) as E.
 replace (Z.of_nat (S (2*P+2))) with (3+(Z.of_nat P+Z.of_nat P))%Z in E by lia. rewrite !Z.pow_add_r in E by lia. change (4^3)%Z with 64%Z in E.
 unfold lin3xw8_pick.needR. unfold lin3e774_residue.scale in N. lia.
Qed.
Section Thin.
Variables (k j i P:nat) (y b c:Z).
Hypothesis I : i<=S j.
Hypothesis K : 6<=k.
Hypothesis J : j+4<=k.
Hypothesis Ep : P=lin3e38_lvl.PL k (S i).
(* two powers: V = 16 (k + j + 11) *)
Local Notation a0 := (Z.of_nat k+Z.of_nat j+11)%Z.
Local Notation X := (4^Z.of_nat P)%Z.
Local Notation Cc := (lin3e39_inst.cT k i).
Local Notation Kc := (5*lin3xy4_adic.Wd k i-27*Z.of_nat P-42)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Lemma thin_nums : (2^(16*a0) | b-Cc)%Z /\ (2^(16*a0) | c-Cc)%Z ->
 (0<Kc /\ (exists m,13<=m /\ Kc-18*Z.of_nat P-20=3*m+1) /\ 0<=8*a0 /\ 2*(8*a0)<=2*Z.of_nat P+5 /\ (2^(2*(8*a0)) | 3*g1+Kc) /\ 12*lin3xw8b_num.thinF P+4*Kc+5000<2^(2*(8*a0)))%Z.
Proof.
 intros (Db & Dc). pose proof (lin3xy4_adic.wd_cone k K i) as ((w & W0 & Ew) & W1 & W2 & P0). rewrite <-Ep in W1,W2,P0.
 pose proof (lin3xz3_adic.size_low k i K) as Lo. rewrite <-Ep in Lo.
 pose proof (lin3xy4_adic.wd_fix k (16*a0) K ltac:(lia) (proj2 (lin3xz3_adic.age_room k j K J)) i) as Fx.
 assert (Thin:(12*lin3xw8b_num.thinF P+4*Kc+5000<2^(16*a0))%Z).
 { destruct (lin3xz3_adic.floors k j i I K J) as ((_ & _ & _ & T) & Sq). rewrite <-Ep in T,Sq.
   rewrite lin3e93_sweep.p4_eq in T. pose proof (lin3xz3_adic.pow_floor k j) as H.
   unfold lin3e774_residue.scale in Sq,H. lia. }
 split;[lia|]. split;[exists (5*w-15*Z.of_nat P-21)%Z;lia|].
 split;[lia|]. split;[lia|]. replace (2*(8*a0))%Z with (16*a0)%Z by ring. split;[|exact Thin].
 assert (Vx:(2^(16*a0) | X)%Z) by (rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
 exact (rest_div _ _ _ _ _ _ _ _ Vx Db Dc Fx).
Qed.
Theorem thin_none : (2^(16*a0) | b-Cc)%Z /\ (2^(16*a0) | c-Cc)%Z -> lin3e42_fast.RegA P -> (0<g1)%Z -> ~lin3xw8b_num.thin7 P (Z.to_N g1).
Proof.
 intros D RA Pos. destruct (thin_nums D) as (A1 & A2 & A3 & A4 & A5 & A6). exact (lin3xy4_rest.thin7_none P Kc (8*a0) g1 A1 A2 A3 A4 A5 Pos (need_at P RA) A6).
Qed.
End Thin.
(* At either front the required amount differs from a multiple of eight
   by -6P-4. Thus the same residue and bound apply to both ladders. *)
Lemma fee_bounds P b c cost g1 n need :
 lin3e42_fast.RegA P -> P mod 4=0 -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c ->
 (0<=cost /\ cost mod 4=0)%Z -> g1=(Z.of_N (lin3e271_full.train_cost P b c)-4-cost)%Z -> (0<g1)%Z ->
 need=(8*Z.of_N (lin3b1_jump.LpN n)-6*Z.of_nat P-4)%Z ->
 ((0<Z.of_N (Z.to_N g1))%Z -> ((Z.of_N (Z.to_N g1)-need) mod 4=1)%Z) /\
 (Z.of_N (Z.to_N g1)<=64*p4 (Pnx P))%Z.
Proof.
 intros RA D4 Yb Zb (Cb & C4) Eg Pos Ne. rewrite Z2N.id by lia.
 pose proof (lin3e724_tok.gold P b c RA D4 Yb Zb) as (_ & Fr).
 pose proof (lin3e722_place.good_fee P b c RA D4 Yb Zb) as (Fu & _).
 change (Z.to_N _) with (lin3e271_full.train_cost P b c) in Fu.
 apply Nat.Lcm0.mod_divide in D4. destruct D4 as (zz & Md).
 split;[clear - Fr C4 Ne Md Eg;lia|clear - Cb Eg Fu Pos;lia].
Qed.
(* The root and the higher rows have different dates, but at rung zero
   they leave the same tape, given the price and the two earlier prices. *)
Section Fee.
Variables (P h:nat) (y b c:Z).
Hypothesis RA : lin3e42_fast.RegA P.
Hypothesis D4 : P mod 4=0.
Hypothesis X3 : (y mod 4=3)%Z.
Hypothesis H2 : 2<=h.
Hypothesis J1 : h+0<P.
Hypothesis W : lin3xu2_seed.windowed P h y.
Hypothesis Y0 : (0<=y)%Z.
Hypothesis Ld : (y<=AP P)%Z.
Hypothesis Sl : exists e a b,lin3xt9_core.ddSlot P y e a b.
Hypothesis On : lin3xu2_core.onStrip P 0 y.
Hypotheses (Yb:lin3e722_price.earlyPrice P b) (Zb:lin3e722_price.earlyPrice P c).
Local Notation X := (4^Z.of_nat P)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Local Notation fee := (lin3e271_full.train_cost P b c).
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Hypothesis Thin : (0<g1)%Z -> ~lin3xw8b_num.thin7 P (Z.to_N g1).
Theorem read_pair gf x0 mg : x0<=1 -> rOK mg -> rOK (mg+1) ->
 lin3e723_intro.priceB P gf -> lin3e723_intro.residueB P gf=3 ->
 lin3xv7_root.readP x0 mg P (fun T=>lin3xu2_row.cascadeBack P 0 y fee (runsB P (Some gf) T)) lin3f27_link.FV (4*P+13).
Proof.
 intros X01 R0 R1 Pb Rb q s Q1 Q2 Fr. pose proof (proj1 (proj1 RA)) as Big.
 destruct (lin3xy4_rest.rest_form P y b c RA D4 (proj1 Yb) (proj1 Zb) Y0 ltac:(lia) Hi) as ((v & Ec) & Eg & Pos).
 pose proof (lin3xx7_read.low_facts P h 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 (Nat.le_0_l _) W Y0 Ld Sl On) as Fa.
 rewrite Ec in Fa. destruct Fa as (_ & _ & _ & All & Tk & T0 & Cb & C4 & _).
 replace (P+(P-P)) with P in Cb,C4 by (clear;lia). pose proof (need_at P RA) as Ne.
 destruct (fee_bounds P b c _ g1 _ _ RA D4 Yb Zb (conj (proj1 Cb) C4) Eg Pos Ne) as (Res & Up).
 cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 assert (Gg:Z.to_N g1=Z.to_N (Z.of_N fee-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))) by (rewrite Eg;reflexivity).
 destruct (lin3xw8b_num.pick7 P (Z.to_N g1) Ne Res Up) as [T|Ready].
 - exfalso. exact (Thin Pos T).
 - rewrite Gg in Ready.
   destruct (lin3xw8b_read.read_pairB false x0 mg P (Z.to_N (v-2))
     (Z.to_N (lin3e775_walk.shortToken P P (lin3e775_seed.lowStart P y)-2)) _ gf q s
     X01 ltac:(lia) D4 (proj1 (proj2 RA)) R0 R1 Hm Tk T0 Ready Pb Rb Q1 Q2 Fr)
     as (o & l & e & S1 & Me & D1).
   exists o,l,e. split;[exact S1|]. split.
   + replace (4*P+13) with (4*P+12+1) by lia. exact Me.
   + intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape.
     cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by lia. exact (D1 T).
Qed.
End Fee.
(* The collision cell of any even row on its strip, date t + 3: the price band, and the rest of the fee outside the thin set *)
Section Any.
Variables (d:ldat) (r:Z) (u i:nat).
Hypothesis E : lin3xw4_even.evenRow d r u i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r u).
Hypothesis L : stripRow d y u.
Local Notation X := (4^Z.of_nat (dP d))%Z.
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)).
Local Notation b := (lin3e570_row.rowPrice d r (S t)).
Local Notation c := (lin3e570_row.rowPrice d r (S (S t))).
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Let RA : lin3e42_fast.RegA P := proj1 E.
Let Pl : lin3e725_tag.plainRow d r := proj1 (proj2 E).
Lemma low_even : exists e a b,lin3xt9_core.ddSlot P y e a b.
Proof. destruct L as (_ & Ld & _ & H2 & J & _). exact (lin3xw4_even.low_slot d r u i E ltac:(lia) Ld). Qed.
Lemma early_even a : 1<=a<u -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a).
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 E)))))))) a). Qed.
Lemma y_even : (0<=y)%Z. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 E))))))). Qed.
Hypothesis Ph : u=t+3.
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Lemma rest_even : (exists v,lin3xu2_core.cascade P 0 y=(nil,(P,P,lin3e775_seed.lowStart P y,v))) /\
 g1=(Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))%Z /\ (0<g1)%Z.
Proof.
 pose proof (proj1 (proj2 Pl)) as D4.
 exact (lin3xy4_rest.rest_form P y b c RA D4 (proj1 (early_even (S t) ltac:(lia))) (proj1 (early_even (S (S t)) ltac:(lia))) y_even ltac:(lia) Hi).
Qed.
Hypothesis Thin : ~lin3xw8b_num.thin7 P (Z.to_N g1).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (lin3e729_caller.returnFields d r u)).
Theorem read_even x0 mg : x0<=1 -> rOK mg -> rOK (mg+1) -> lin3xu3_core.eRead x0 P mg lin3f27_link.FV slot.
Proof.
 intros X01 R0 R1. apply (lin3xu3_core.exact_read _ x0 (4*P+13));[apply le_n|].
 destruct (lin3xw4_even.fee_third d r u i E Ph) as (js & gf & F & _ & Pb & Rb).
 unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 pose proof L as (_ & Ld & (On & _) & H2 & J1 & _ & W).
 exact (read_pair P (dh d) y b c RA (proj1 (proj2 Pl)) (lin3xw4_even.row_mod d r u i E) H2 J1 W y_even Ld low_even On
   (early_even (S t) ltac:(lia)) (early_even (S (S t)) ltac:(lia)) Lo Hi (fun _=>Thin) gf x0 mg X01 R0 R1 Pb Rb).
Qed.
End Any.

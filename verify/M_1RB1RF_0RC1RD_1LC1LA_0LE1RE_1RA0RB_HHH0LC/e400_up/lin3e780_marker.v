From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e41_tow lin3e42_fast lin3e476_step lin3e52_even lin3e537_cross lin3e570_lift lin3e570_row lin3e584_plan lin3e584_row lin3e611_train lin3e626_kind lin3e631_shape lin3e634_seed lin3e636_base lin3e636_ports lin3e637_credit lin3e637_second lin3e642_pay lin3e687_row lin3e756_wide lin3e763_chain lin3e779_back lin3e780_age lin3e780_size lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e221_loop lin3e476_step lin3e570_row lin3e584_row lin3e584_plan lin3e642_pay lin3e42_fast lin3e687_row lin3e779_back lin3e763_chain lin3e756_wide lin3e636_base lin3e636_ports lin3e570_lift lin3e626_kind lin3e631_shape lin3e637_credit lin3e780_age lin3e637_second lin3e537_cross lin3e634_seed lin3e611_train lin3b2_rle lin3e52_even lin3e780_size.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount visits_left.
Local Opaque lin3e546_gate.rootLimit lin3e602_seed.measuredSeed lin3e606_gate.LevelInv.
Local Opaque dbAt lin3e686_select.startDepth lin3e692_back.paidMarker.
Local Opaque lin3e694_back.paidOne.
Local Transparent lin3e606_gate.LevelInv.
Local Opaque lin3e93_sweep.p4 dP profile amount dbAt altitude.
Lemma paid_suffix n Q p e t u f w y R :
 1<=u -> receipt n Q p e t u f w y R ->
 suffix (earlyKind t) (earlyWidth t u e)=den R 0inf.
Proof.
 intros U (ds & ss & Bs & C & x & v & _ & _ & _ & _ & _ & _ & _ & Back).
 destruct t;destruct Back as [_ W].
 - change (lin3e52_even.fzV (S (S (u+e+1))) 0inf=den R 0inf).
   unfold endSize in W. replace (S (S (u+e+1))) with (3+(u-1+S e)) by lia. exact W.
 - unfold earlyWidth. rewrite Nat.add_0_r. exact W.
Qed.
Definition firstAdmission k z :=
 loneAdmission (profile k (S z)) (next_input (profile k z) (amount k z) 1).
Definition afterMarker n t u z dst :=
 let k:=level n in let d:=profile k z in let r:=amount k z in let C:=Pnx (dP d) in
 let A:=clockState n (leaders k z) (dP d) (rowIn d r) in
 let s:=earlyKind t in let p:=earlyWidth t u (dbAt k z) in
 let b:=evenKind s in let q:=evenWidth s p (PEof C) in
 exists R y w,suffix b q=den R 0inf /\ payBand p (PEof C) y /\
 emptySlots (profile k (S z)) (next_input d r 1) 1 (N.of_nat y) w nil /\
 readyChild (profile k (S z)) (next_input d r 1) b q k w /\
 shifted A d r 1 R 1 w dst.
Theorem early_marker n t u g r z src :
 Wide n t u g r z Early src -> firstAdmission (level n) z ->
 exists c dst,src -[tm]->+ c /\ pricedOne n t u g r z c /\
 c -[tm]->+ dst /\ afterMarker n t u z dst.
Proof.
 intros W Price.
 destruct (early_band _ _ _ _ _ _ _ W) as
   [(Flat & _ & Mark & _) (c & Run & One)].
 exists c. pose proof One as (f & w & y & R & _ & _ & Bill & Pay & Slot & On).
 destruct W as [Entry [L [Size _]]]. set (k:=level n) in *.
 assert (K:7<=k) by (unfold k,level;pose proof (proj1 Entry);lia).
 pose proof (first_blocks k z K L) as [B F].
 destruct (drive_width k z t u K L Size) as (Lo & Hi & Eq & Ready & Width).
 set (d:=profile k z) in *. set (a:=amount k z) in *. set (e:=dbAt k z) in *.
 set (P:=dP d) in *. set (D:=leaders k z) in *.
 set (q0:=S (u+e)-S (Pnx P)) in *.
 assert (U:1<=u) by (destruct Size as [H _];unfold reserve_at in H;destruct t;lia).
 assert (Band:payBand q0 (S (Pnx P)) y) by (unfold payBand;rewrite Eq;exact Pay).
 assert (Reg:RegA P) by exact (regA_PL k (S (S (rowIndex z))) ltac:(lia)).
 pose proof (proj1 (profile_next k z)) as Next. fold d P in Next.
 assert (RegC:RegA (Pnx P)).
 { rewrite <-Next. exact (regA_PL k (S (S (rowIndex (S z)))) ltac:(lia)). }
 pose proof (left_enough (k-6-z)) as Time.
 destruct (take_marker d a 1 (profile k (S z)) (earlyKind t) (earlyWidth t u e) _ _ (visits_left (k-6-z)) R c q0 y
   Reg Next RegC ltac:(lia) eq_refl Flat Mark B F Price Lo Hi Band Slot Ready
   (paid_suffix _ _ _ _ _ _ _ _ _ _ U Bill) On)
   as (Rt & v & b & dst & Tail & Paid & Empty & Move & Done).
 exists dst. split;[exact Run|]. split;[exact One|]. split;[exact Move|].
 exists Rt,v,b. split;[exact Tail|]. split;[exact Paid|]. split;[exact Empty|].
 split;[|exact Done]. unfold readyChild. fold k. rewrite Next.
 split;[exact Width|]. exists v. split;[|exact Empty].
 apply (lin3e637_credit.early_return (Pnx P) (earlyKind t) (earlyWidth t u e) v).
 - exact (Nat.le_trans 2 20 _ ltac:(lia) (proj1 (proj2 Ready))).
 - pose proof (proj2 Width). lia.
 - exact Paid.
Qed.

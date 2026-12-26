From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_div lin3e271_full lin3e288_reserve lin3e299_loose lin3e34_tr lin3e40_l3 lin3e41_fin lin3e514_deficit lin3e525_tick lin3e560_gap lin3e93_sweep lin3h22_values lin3h24_nine lin3h24_row lin3h30_ladder lin3h32_rows lin3h42_rect.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e560_gap.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h24_row lin3h24_nine lin3h30_ladder lin3e40_l3 lin3e271_full lin3e20_zone lin3e514_deficit lin3e223_place lin3e34_tr lin3e525_tick lin3h22_values lin3e299_loose lin3e227_upper lin3e257_div lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h32_rows lin3h42_rect lin3h24_nine.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Opaque lin3e242_fall.rest4 lin3e242_fall.credit4.
Section Link.
Variable n:nat.
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Hypothesis K : 9<=ka<=17.
Variables kc jc kk:nat.
Local Notation d2 := (lin3e41_fin.d3K (level n) kc jc kk).
Local Notation carriesR := lin3h24_row.carries.
Local Notation amt u := (@lin3h22_values.amountAt true (level n) u).
Local Notation up := (lin3e514_deficit.upstairs (level n)).
Local Notation d9 := (lin3e41_fin.d3K (level n) 0 0 0).
Definition carryLaw : Prop := forall (tok p:nat), 2*C+6<=p -> p+4<=4*C+9 -> strongPrice p tok ->
 carriesR d2 [] (rowTwoState ka tok) [] (amt 4).
Definition birthLaw : Prop := forall G:N,
 let rs:=[amt 4;(4*amt 4-3*amt 3)%Z] in
 let x1:=amt 5 in let x2:=amt 6 in let x3:=amt 7 in let x4:=amt 8 in
 let rs1:=newL up x1 rs in let a:=lastPaid up x1 rs in
 let rs2:=removelast (newL up x2 rs1) in let b:=lastPaid up x2 rs1 in
 let rs3:=newL up x3 rs2 in let c:=lastPaid up x3 rs2 in
 let g:=lin3e271_full.train_cost up b c in let gf:=save up G a b in let d:=lastPaid up x4 rs3 in
 let rs4:=removelast (newL up x4 rs3) in let G4:=(Z.to_N (lin3e257_div.token up d g)-2)%N in
 let v:=lin3e525_tick.further up d g gf in
 lin3e288_reserve.rich up G -> lin3e525_tick.readyGap d9 (rs3,lin3e525_tick.sixGap up,Some g,Some gf) ->
 (lin3e227_upper.tollL (Pnx up)+9*p4 (S (Pnx up))<=Z.of_N G)%Z ->
 Rise up x4 [lin3e34_tr.lvOf up (rs3,lin3e525_tick.sixGap up,Some g,Some gf)]
   [lin3e34_tr.lvOf up (rs4,G4,None,None);lin3e299_loose.loose (Pnx up) v] /\
 lin3e525_tick.readyGap d9 (rs4,G4,None,None) /\ lin3e288_reserve.rich up G4 /\
 @ladder true ka 8 0 rs4 /\ length rs4=4 /\
 (Z.of_N G-9*p4 (S (Pnx up))<=v<=Z.of_N G+4*lin3e40_l3.M3K ka)%Z.
Local Notation xf := (fun u:nat=>@lin3h22_values.amountAt true (level n) u).
Definition rectLaw (U Kk:nat) : Prop := lin3h42_rect.rowRect d2 (lin3h32_rows.W2 ka) xf U Kk.
End Link.

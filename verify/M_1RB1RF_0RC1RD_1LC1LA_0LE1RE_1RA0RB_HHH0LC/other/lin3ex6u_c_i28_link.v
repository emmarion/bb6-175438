From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e230_fire lin3e233_train lin3e242_limit lin3e255_tick lin3e41_fin lin3e514_deficit lin3e532_budget lin3e560_gap lin3h09_side lin3h12_route lin3h15_e504_hist lin3h15_e505_step lin3h16_e512_turn lin3h16_e526_test lin3h17_e512_turn lin3h18_cycle lin3h20_cycle lin3h22_values lin3h24_row lin3h30_ladder lin3h32_rows lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e532_budget lin3h09_side lin3h12_route lin3e230_fire lin3e560_gap lin3h15_e505_step lin3e233_train.
Import ListNotations.
From L3 Require Import lin3e242_limit lin3e226_space lin3h24_row lin3h30_ladder lin3e20_zone lin3e514_deficit lin3e223_place lin3h15_e504_hist lin3h16_e512_turn lin3h17_e512_turn lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h32_rows.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
From L3 Require Import lin3h20_cycle.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation irrFar := lin3h09_side.irrFar.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Opaque lin3h11_token.tokT lin3h11_token.gapT lin3e242_fall.rest4 lin3e242_fall.credit4.
Section Link.
Variable n:nat.
Local Notation ka := (level n).
Local Notation e := (lin3e226_space.exitSize n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation E := (lin3e226_space.exitSize n+third (level n)+3).
Local Notation E2 := (finalSize (PEof (Pnx (upperP (level n)))) (lin3e226_space.exitSize n+third (level n)+3-1)).
Local Notation d0 := (@lin3h16_e526_test.descriptor true (level n)).
Hypothesis K : 9<=ka<=17.
Variables kc jc kk:nat.
Local Notation d2 := (lin3e41_fin.d3K (level n) kc jc kk).
Local Notation E3 := (3+lin3e233_train.z3 (S (Pnx (Pnx (upperP (level n)))))
  (finalSize (PEof (Pnx (upperP (level n)))) (lin3e226_space.exitSize n+third (level n)+3-1)-2)).
Local Notation rowAt := lin3h20_cycle.rowAt.
Local Notation carriesR := lin3h24_row.carries.
Local Notation rootD h := (lin3e255_tick.root (level n) h h 3).
Local Notation frame27 := (@frame true (level n) 27 (@lin3h16_e512_turn.lastRow true (level n) 12 (@lin3h17_e512_turn.refund true (level n) 10))).
Local Notation due27 := (@lin3h15_e504_hist.due true (level n) 27).
Local Notation readyK D := (@lin3h18_cycle.rowReady true (level n) D (@lin3h17_e512_turn.refund true (level n) (D-2))).
Local Notation amt u := (@lin3h22_values.amountAt true (level n) u).
Local Notation up := (lin3e514_deficit.upstairs (level n)).
Local Notation d9 := (lin3e41_fin.d3K (level n) 0 0 0).
Local Notation xf := (fun u:nat=>@lin3h22_values.amountAt true (level n) u).
Local Notation rs4 := [amt 4;(4*amt 4-3*amt 3)%Z].
Local Notation zE := (S (lin3e233_train.z3 (S (Pnx (Pnx (upperP (level n)))))
  (finalSize (PEof (Pnx (upperP (level n)))) (lin3e226_space.exitSize n+third (level n)+3-1)-2))).
Definition rectLaw (U Kk:nat) : Prop := lin3x17_row.rowRect d2 (lin3h32_rows.W2 ka) xf U Kk.
End Link.
